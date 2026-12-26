//! State of the simulator: what the viewer has chosen, and the animations.

use crate::draw::{blocks, grid, network};
use crate::forwarding::{self, Network, Situation};
use crate::semisimple;
use std::collections::VecDeque;

/// Largest dimension on each axis of the grid of pairs.
pub const GRID: u32 = 7;
pub const MAX_FACTORS: usize = 3;
pub const MAX_SIZE: usize = 4;
pub const COUNT: std::ops::RangeInclusive<i64> = -3..=6;
pub const MAX_START: i64 = 4;
/// Copies in one story beyond which forwarding by hand stops.
pub const MAX_COPIES: i64 = 60;

const FOLD_MS: f64 = 3200.0;
const FLY_MS: f64 = 1100.0;
const FORWARD_MS: f64 = 850.0;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Lang {
    It,
    En,
}

impl Lang {
    pub fn pick<'a>(self, it: &'a str, en: &'a str) -> &'a str {
        match self {
            Lang::It => it,
            Lang::En => en,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Scene {
    Subtract,
    Blocks,
    Forward,
}

pub struct Grid {
    pub pair: (u32, u32),
    /// 0: grid of pairs; 1: slid along the diagonals; 2: unfolded into a line.
    pub fold: f64,
    pub folded: bool,
}

pub struct Blocks {
    /// Sizes `n_i` of the matrix factors; size 1 is the field itself.
    pub ring: Vec<usize>,
    /// Coordinates of the chosen element of K0.
    pub class: Vec<i64>,
    /// Progress of the columns that fly out of the ring; 1 when at rest.
    pub fly: f64,
}

#[derive(Clone, Copy)]
pub struct Flight {
    pub story: usize,
    pub node: usize,
    pub t: f64,
}

pub struct Forwarding {
    pub is_a: bool,
    pub start: [Situation; 2],
    pub now: [Situation; 2],
    pub flight: Option<Flight>,
    pub queue: VecDeque<(usize, usize)>,
    /// The viewer asked whether the stories can meet.
    pub asked: bool,
}

impl Forwarding {
    pub fn network(&self) -> &'static Network {
        if self.is_a { &forwarding::A } else { &forwarding::B }
    }

    pub fn same_class(&self) -> bool {
        forwarding::same_class(self.network(), self.start[0], self.start[1])
    }

    pub fn busy(&self) -> bool {
        self.flight.is_some() || !self.queue.is_empty()
    }

    pub fn can_forward(&self, story: usize, node: usize) -> bool {
        let x = self.now[story];
        !self.busy() && x[node] > 0 && x[0] + x[1] < MAX_COPIES
    }

    fn restart(&mut self) {
        self.now = self.start;
        self.flight = None;
        self.queue.clear();
        self.asked = false;
    }

    fn ask(&mut self) {
        self.restart();
        self.asked = true;
        if let Some(m) = forwarding::meeting(self.network(), self.start[0], self.start[1]) {
            for (story, steps) in m.steps.iter().enumerate() {
                self.queue.extend(steps.iter().map(|&node| (story, node)));
            }
        }
    }

    fn tick(&mut self, ms: f64) -> bool {
        if self.flight.is_none() {
            self.flight = self.queue.pop_front().map(|(story, node)| Flight { story, node, t: 0.0 });
        }
        let Some(f) = &mut self.flight else {
            return false;
        };
        f.t += ms / FORWARD_MS;
        if f.t >= 1.0 {
            let Flight { story, node, .. } = *f;
            if let Some(next) = forwarding::forward(self.network(), self.now[story], node) {
                self.now[story] = next;
            }
            self.flight = None;
        }
        self.busy()
    }
}

pub struct App {
    pub lang: Lang,
    pub scene: Scene,
    pub grid: Grid,
    pub blocks: Blocks,
    pub net: Forwarding,
}

impl Default for App {
    fn default() -> Self {
        App {
            lang: Lang::En,
            scene: Scene::Subtract,
            grid: Grid { pair: (5, 3), fold: 0.0, folded: false },
            blocks: Blocks { ring: vec![1, 2], class: vec![1, 2], fly: 1.0 },
            net: Forwarding {
                is_a: true,
                start: [[1, 0], [3, 0]],
                now: [[1, 0], [3, 0]],
                flight: None,
                queue: VecDeque::new(),
                asked: false,
            },
        }
    }
}

fn step(value: u32, up: bool, max: u32) -> u32 {
    if up { (value + 1).min(max) } else { value.saturating_sub(1) }
}

impl App {
    /// Applies an action written as `name` or `name:argument:argument`.
    /// Actions that are unknown or not allowed now change nothing.
    pub fn act(&mut self, action: &str) {
        let parts: Vec<&str> = action.split(':').collect();
        let number = |i: usize| parts.get(i).and_then(|p| p.parse::<usize>().ok());
        let up = parts.last() == Some(&"+");
        match parts[0] {
            "lang" => self.lang = if parts.get(1) == Some(&"it") { Lang::It } else { Lang::En },
            "scene" => match number(1) {
                Some(1) => self.scene = Scene::Subtract,
                Some(2) => self.scene = Scene::Blocks,
                Some(3) => self.scene = Scene::Forward,
                _ => {}
            },
            "main" => match self.scene {
                Scene::Subtract => self.act("fold"),
                Scene::Blocks => self.act("regular"),
                Scene::Forward => self.act("ask"),
            },

            "pair" => {
                if let (Some(a), Some(b)) = (number(1), number(2)) {
                    self.grid.pair = ((a as u32).min(GRID), (b as u32).min(GRID));
                }
            }
            "a" => self.grid.pair.0 = step(self.grid.pair.0, up, GRID),
            "b" => self.grid.pair.1 = step(self.grid.pair.1, up, GRID),
            "both" => {
                let (a, b) = self.grid.pair;
                if up && a.max(b) < GRID {
                    self.grid.pair = (a + 1, b + 1);
                } else if !up && a.min(b) > 0 {
                    self.grid.pair = (a - 1, b - 1);
                }
            }
            "fold" => self.grid.folded = !self.grid.folded,

            "ring" => {
                let sizes: Vec<usize> = parts[1..].iter().filter_map(|p| p.parse().ok()).collect();
                if (1..=MAX_FACTORS).contains(&sizes.len()) && sizes.iter().all(|n| (1..=MAX_SIZE).contains(n)) {
                    self.blocks.class = sizes.iter().map(|&n| n as i64).collect();
                    self.blocks.ring = sizes;
                    self.blocks.fly = 0.0;
                }
            }
            "count" => {
                if let Some(c) = number(1).and_then(|i| self.blocks.class.get_mut(i)) {
                    let next = if up { *c + 1 } else { *c - 1 };
                    if COUNT.contains(&next) {
                        *c = next;
                    }
                    self.blocks.fly = 1.0;
                }
            }
            "regular" => {
                self.blocks.class = semisimple::regular_class(&self.blocks.ring);
                self.blocks.fly = 0.0;
            }
            "empty" => {
                self.blocks.class.fill(0);
                self.blocks.fly = 1.0;
            }

            "network" => {
                self.net.is_a = parts.get(1) == Some(&"a");
                self.net.restart();
            }
            "starts" => {
                let n: Vec<i64> = parts[1..].iter().filter_map(|p| p.parse().ok()).collect();
                if let [p, q, r, s] = n[..]
                    && n.iter().all(|x| (0..=MAX_START).contains(x))
                    && p + q > 0
                    && r + s > 0
                {
                    self.net.start = [[p, q], [r, s]];
                    self.net.restart();
                }
            }
            "start" => {
                if let (Some(story @ 0..=1), Some(node @ 0..=1)) = (number(1), number(2)) {
                    let mut x = self.net.start[story];
                    x[node] += if up { 1 } else { -1 };
                    if (0..=MAX_START).contains(&x[node]) && x[0] + x[1] > 0 {
                        self.net.start[story] = x;
                        self.net.restart();
                    }
                }
            }
            "forward" => {
                if let (Some(story @ 0..=1), Some(node @ 0..=1)) = (number(1), number(2))
                    && self.net.can_forward(story, node)
                {
                    self.net.asked = false;
                    self.net.queue.push_back((story, node));
                }
            }
            "ask" => self.net.ask(),
            "restart" => self.net.restart(),
            _ => {}
        }
    }

    /// Advances the animations; true while something still moves.
    pub fn tick(&mut self, ms: f64) -> bool {
        let g = &mut self.grid;
        let target = if g.folded { 2.0 } else { 0.0 };
        let d = 2.0 * ms / FOLD_MS;
        g.fold = if g.fold < target { (g.fold + d).min(target) } else { (g.fold - d).max(target) };
        self.blocks.fly = (self.blocks.fly + ms / FLY_MS).min(1.0);
        let moving = self.net.tick(ms);
        moving || self.grid.fold != target || self.blocks.fly < 1.0
    }

    /// The picture, as SVG for a stage of the given size in CSS pixels.
    pub fn stage(&self, w: f64, h: f64) -> String {
        match self.scene {
            Scene::Subtract => grid(self, w, h),
            Scene::Blocks => blocks(self, w, h),
            Scene::Forward => network(self, w, h),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn settle(app: &mut App) {
        for _ in 0..10_000 {
            if !app.tick(50.0) {
                return;
            }
        }
        panic!("animation never ends");
    }

    #[test]
    fn stories_meet_exactly_when_the_simulator_says_so() {
        for net in ["network:a", "network:b"] {
            for starts in ["starts:1:0:3:0", "starts:1:0:0:1", "starts:4:4:0:1", "starts:2:1:2:1"] {
                let mut app = App::default();
                for action in [net, starts, "ask"] {
                    app.act(action);
                }
                settle(&mut app);
                assert_eq!(app.net.now[0] == app.net.now[1], app.net.same_class(), "{net} {starts}");
            }
        }
    }

    #[test]
    fn same_story_two_answers() {
        let mut app = App::default();
        app.act("starts:1:0:3:0");
        assert!(app.net.same_class());
        app.act("network:b");
        assert!(!app.net.same_class());
    }

    #[test]
    fn bad_actions_change_nothing_and_do_not_panic() {
        let mut app = App::default();
        for action in [
            "",
            ":",
            "pair",
            "pair:x:1",
            "count:9:+",
            "ring",
            "ring:0",
            "ring:5",
            "ring:1:1:1:1",
            "start:2:0:+",
            "starts:0:0:1:0",
            "starts:9:0:1:0",
            "forward:0:1",
            "forward:7:7",
            "scene:9",
        ] {
            app.act(action);
        }
        settle(&mut app);
        assert_eq!(app.grid.pair, (5, 3));
        assert_eq!(app.blocks.ring, [1, 2]);
        assert_eq!(app.net.now, [[1, 0], [3, 0]]);
    }

    #[test]
    fn limits_hold_and_every_view_is_drawn_without_nan() {
        for lang in ["lang:it", "lang:en"] {
            let mut app = App::default();
            app.act(lang);
            for scene in ["scene:1", "scene:2", "scene:3"] {
                app.act(scene);
                for action in [
                    "a:+",
                    "b:-",
                    "both:+",
                    "fold",
                    "ring:4:4:4",
                    "count:0:+",
                    "count:1:-",
                    "empty",
                    "ring:1",
                    "regular",
                    "start:0:1:+",
                    "forward:0:0",
                    "ask",
                ] {
                    for _ in 0..12 {
                        app.act(action);
                    }
                    for _ in 0..4 {
                        app.tick(170.0);
                        for (w, h) in [(1.0, 1.0), (340.0, 420.0), (900.0, 600.0)] {
                            let picture = app.stage(w, h);
                            assert!(!picture.contains("NaN") && !picture.contains("inf"), "{action}");
                            assert!(!picture.contains("width='-") && !picture.contains(" r='-"), "{action}");
                            assert!(crate::text::panel(&app).starts_with("<h1>"));
                        }
                    }
                    assert!(app.grid.pair.0 <= GRID && app.grid.pair.1 <= GRID);
                    assert!(app.blocks.class.iter().all(|c| COUNT.contains(c)));
                }
                settle(&mut app);
            }
        }
    }
}
