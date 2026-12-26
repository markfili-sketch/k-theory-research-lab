//! The three pictures, written as SVG. Colours are CSS variables of the page.

use crate::app::{App, GRID};
use crate::completion;
use crate::text::signed;
use std::f64::consts::PI;
use std::fmt::Write;

type Point = (f64, f64);

fn ease(t: f64) -> f64 {
    let t = t.clamp(0.0, 1.0);
    t * t * (3.0 - 2.0 * t)
}

fn mix(a: f64, b: f64, t: f64) -> f64 {
    a + (b - a) * t
}

fn text(out: &mut String, (x, y): Point, class: &str, content: &str) {
    let _ = write!(out, "<text x='{x:.1}' y='{y:.1}' class='{class}'>{content}</text>");
}

fn line(out: &mut String, a: Point, b: Point, class: &str) {
    let _ = write!(out, "<line x1='{:.1}' y1='{:.1}' x2='{:.1}' y2='{:.1}' class='{class}'/>", a.0, a.1, b.0, b.1);
}

/// Pairs `(a, b)`: they slide along the diagonals, then the vertical axis turns
/// into the negative half of a line.
pub fn grid(app: &App, w: f64, h: f64) -> String {
    let g = &app.grid;
    let n = f64::from(GRID);
    let (slide, turn) = (ease(g.fold), ease(g.fold - 1.0));
    let small = ((w - 48.0) / (2.0 * n + 0.6)).clamp(1.0, 72.0);
    let large = ((w - 80.0) / (n + 0.4)).min((h - 84.0) / (n + 0.4)).max(1.0);
    // Make room for the negative half while sliding, before the axis turns.
    let s = mix(large, small.min(large), slide) + (small - small.min(large)) * turn;
    let origin =
        (mix((w - n * large) / 2.0 + 10.0, w / 2.0, slide), mix(h - (h - n * large) / 2.0 - 8.0, h / 2.0, turn));
    let angle = PI / 2.0 * (1.0 + turn);
    let at = |a: u32, b: u32| -> Point {
        let m = f64::from(a.min(b)) * slide;
        let (p, q) = (f64::from(a) - m, f64::from(b) - m);
        (origin.0 + s * (p + q * angle.cos()), origin.1 - s * q * angle.sin())
    };
    let chosen = completion::class(g.pair);
    let mut out = String::new();

    line(&mut out, at(0, 0), at(GRID, 0), "axis");
    line(&mut out, at(0, 0), at(0, GRID), "axis");
    for d in 1 - i64::from(GRID)..i64::from(GRID) {
        let (a, b) = if d >= 0 { (d as u32, 0) } else { (0, -d as u32) };
        let far = GRID - a.max(b);
        let class = if d == chosen { "diagonal on" } else { "diagonal" };
        if d != chosen {
            line(&mut out, at(a, b), at(a + far, b + far), class);
        }
    }
    let (a, b) = completion::reduced(g.pair);
    let far = GRID - a.max(b);
    line(&mut out, at(a, b), at(a + far, b + far), "diagonal on");

    let r = (s * 0.11).max(3.5);
    for a in 0..=GRID {
        for b in 0..=GRID {
            let (x, y) = at(a, b);
            let on = completion::class((a, b)) == chosen;
            let class = if on { "dot on" } else { "dot" };
            let radius = if on { r * 1.45 } else { r };
            let _ = write!(out, "<circle cx='{x:.1}' cy='{y:.1}' r='{radius:.1}' class='{class}'/>");
        }
    }
    let (x, y) = at(g.pair.0, g.pair.1);
    let _ = write!(out, "<circle cx='{x:.1}' cy='{y:.1}' r='{:.1}' class='ring'/>", r * 2.6);

    let off = (s * 0.42).clamp(22.0, 30.0);
    let normal = angle + PI / 2.0;
    for k in 0..=GRID {
        let (x, y) = at(k, 0);
        text(&mut out, (x, y + off), "num", &k.to_string());
        if k > 0 {
            let (x, y) = at(0, k);
            let label = if turn > 0.5 { format!("−{k}") } else { k.to_string() };
            text(&mut out, (x + off * normal.cos(), y - off * normal.sin()), "num", &label);
        }
    }
    if g.fold == 0.0 {
        let (x, y) = at(GRID, 0);
        text(&mut out, (x + 26.0, y + 1.0), "name", "a");
        let (x, y) = at(0, GRID);
        text(&mut out, (x, y - 24.0), "name", "b");
        // Transparent targets, so that a finger can hit a point.
        for a in 0..=GRID {
            for b in 0..=GRID {
                let (x, y) = at(a, b);
                let _ = write!(
                    out,
                    "<rect x='{:.1}' y='{:.1}' width='{s:.1}' height='{s:.1}' class='hit' data-act='pair:{a}:{b}'/>",
                    x - s / 2.0,
                    y - s / 2.0
                );
            }
        }
    }
    if g.fold == 2.0 {
        text(&mut out, (x, y - s.max(34.0)), "big c0", &signed(chosen));
    }
    out
}

/// Left edges of columns grouped by factor, and the total width, in cells.
fn columns(widths: &[usize], column: f64, gap: f64) -> (Vec<f64>, f64) {
    let (mut edges, mut x) = (Vec::new(), 0.0);
    for &n in widths {
        edges.push(x);
        x += n.max(1) as f64 * column + gap;
    }
    (edges, x - gap)
}

/// The ring as square matrices on top, the chosen class as columns below.
pub fn blocks(app: &App, w: f64, h: f64) -> String {
    const COLUMN: f64 = 1.22;
    const GAP: f64 = 1.5;
    let b = &app.blocks;
    let tall = *b.ring.iter().max().expect("a ring has a factor") as f64;
    let counts: Vec<usize> = b.class.iter().map(|c| c.unsigned_abs() as usize).collect();
    let (ring_x, ring_w) = columns(&b.ring, 1.0, GAP);
    let (shelf_x, shelf_w) = columns(&counts, COLUMN, GAP);
    let cell = ((w - 40.0) / ring_w.max(shelf_w)).min((h - 190.0) / (2.0 * tall)).clamp(4.0, 54.0);
    let spare = (h - 190.0 - 2.0 * tall * cell) / 3.0;
    let ring_base = 44.0 + spare + tall * cell;
    let shelf_base = ring_base + 86.0 + spare + tall * cell;
    let ring_left = (w - ring_w * cell) / 2.0;
    let shelf_left = (w - shelf_w * cell) / 2.0;
    let t = ease(b.fly);

    let mut out = String::new();
    text(&mut out, (w / 2.0, 24.0), "title", app.lang.pick("L’anello", "The ring"));
    let column = |out: &mut String, x: f64, base: f64, n: usize, class: &str| {
        for k in 0..n {
            let _ = write!(
                out,
                "<rect x='{:.1}' y='{:.1}' width='{:.1}' height='{:.1}' rx='{:.1}' class='{class}'/>",
                x + 1.0,
                base - (k + 1) as f64 * cell + 1.0,
                cell - 2.0,
                cell - 2.0,
                cell * 0.12
            );
        }
    };
    for (i, &n) in b.ring.iter().enumerate() {
        let left = ring_left + ring_x[i] * cell;
        let middle = left + n as f64 * cell / 2.0;
        for k in 0..n {
            let class = format!("cell f{i}{}", if k % 2 == 1 { " alt" } else { "" });
            column(&mut out, left + k as f64 * cell, ring_base, n, &class);
        }
        let name = if n == 1 { "F".to_string() } else { format!("M{}(F)", sub(n)) };
        text(&mut out, (middle, ring_base + 24.0), "num", &name);
        if i > 0 {
            text(&mut out, (left - GAP * cell / 2.0, ring_base - cell * 0.5), "times", "×");
        }

        let width = counts[i].max(1) as f64 * COLUMN * cell;
        let left = shelf_left + shelf_x[i] * cell;
        line(&mut out, (left, shelf_base + 4.0), (left + width, shelf_base + 4.0), "axis");
        for k in 0..counts[i] {
            let x = left + (k as f64 * COLUMN + (COLUMN - 1.0) / 2.0) * cell;
            if b.class[i] < 0 {
                column(&mut out, x, shelf_base, n, &format!("debt f{i}"));
            } else {
                let from = ring_left + (ring_x[i] + k.min(n - 1) as f64) * cell;
                column(&mut out, mix(from, x, t), mix(ring_base, shelf_base, t), n, &format!("cell f{i}"));
            }
        }
        text(&mut out, (left + width / 2.0, shelf_base + 36.0), &format!("big c{i}"), &signed(b.class[i]));
    }
    // Last, so that the columns pass behind it.
    text(&mut out, (w / 2.0, ring_base + 74.0), "title halo", app.lang.pick("Il tuo modulo", "Your module"));
    out
}

pub fn sub(n: usize) -> String {
    n.to_string().chars().map(|c| char::from_u32(0x2080 + c as u32 - '0' as u32).unwrap_or(c)).collect()
}

fn bezier(p: [Point; 4], t: f64) -> Point {
    let u = 1.0 - t;
    let k = [u * u * u, 3.0 * u * u * t, 3.0 * u * t * t, t * t * t];
    (0..4).fold((0.0, 0.0), |q, i| (q.0 + k[i] * p[i].0, q.1 + k[i] * p[i].1))
}

/// Two copies of the network, one for each story.
pub fn network(app: &App, w: f64, h: f64) -> String {
    let net = &app.net;
    let m = net.network();
    let row = h / 2.0;
    let r = (row * 0.27).min(w * 0.125).clamp(1.0, 84.0);
    let reach = (w * 0.21).min(r * 2.9);
    let mut out = String::from(
        "<defs><marker id='tip' viewBox='0 0 10 10' refX='8' refY='5' markerWidth='7' markerHeight='7' \
         markerUnits='userSpaceOnUse' orient='auto'><path d='M0 0L10 5L0 10z' class='tip'/></marker></defs>",
    );
    line(&mut out, (0.0, row), (w, row), "axis faint");
    for story in 0..2 {
        let cy = row * story as f64 + row * 0.56;
        let centre = [(w / 2.0 - reach, cy), (w / 2.0 + reach, cy)];
        // Edge i -> j: a loop on the outer side, or an arc to the other node.
        let edge = |i: usize, j: usize| -> [Point; 4] {
            let side = if i == 0 { -1.0 } else { 1.0 };
            let (x, y) = centre[i];
            let turn = |deg: f64, k: f64| {
                let a = deg * PI / 180.0;
                (x + side * r * k * a.cos(), y + r * k * a.sin())
            };
            if i == j {
                [turn(-32.0, 1.04), turn(-32.0, 2.1), turn(32.0, 2.1), turn(32.0, 1.08)]
            } else {
                let up = if i == 0 { -1.0 } else { 1.0 };
                let (cos, sin) = (0.8 * r, 0.62 * r * up);
                let to = centre[j];
                let bend = 1.15 * r * up;
                [
                    (x - side * cos, y + sin),
                    (x - side * reach * 0.8, y + bend),
                    (to.0 + side * reach * 0.8, y + bend),
                    (to.0 + side * cos * 1.05, y + sin * 1.08),
                ]
            }
        };
        text(
            &mut out,
            (16.0, row * story as f64 + 26.0),
            &format!("title left c{story}"),
            &format!("{} {}", app.lang.pick("Storia", "Story"), story + 1),
        );
        for (i, targets) in m.iter().enumerate() {
            for (j, &copies) in targets.iter().enumerate().filter(|(_, c)| **c > 0) {
                let p = edge(i, j);
                let _ = write!(
                    out,
                    "<path d='M{:.1} {:.1}C{:.1} {:.1} {:.1} {:.1} {:.1} {:.1}' class='edge' marker-end='url(#tip)'/>",
                    p[0].0, p[0].1, p[1].0, p[1].1, p[2].0, p[2].1, p[3].0, p[3].1
                );
                let (x, y) = bezier(p, 0.5);
                text(&mut out, (x, y), "count", &format!("×{copies}"));
            }
        }
        let flight = net.flight.filter(|f| f.story == story);
        let mut shown = net.now[story];
        if let Some(f) = flight {
            shown[f.node] -= 1;
        }
        for (i, &(x, y)) in centre.iter().enumerate() {
            let ready = net.can_forward(story, i);
            let label = format!(
                "{} {}, {} {}: {} {}",
                app.lang.pick("Storia", "Story"),
                story + 1,
                app.lang.pick("nodo", "node"),
                i + 1,
                app.lang.pick("inoltra una copia, copie", "forward one copy, copies"),
                shown[i]
            );
            let _ = write!(
                out,
                "<g id='node-{story}-{i}' class='node c{story}{}' role='button' tabindex='0' aria-label='{label}' \
                 aria-disabled='{}' data-act='forward:{story}:{i}'><circle cx='{x:.1}' cy='{y:.1}' r='{r:.1}'/>",
                if ready { " ready" } else { "" },
                !ready
            );
            // Copies in a sunflower pattern above, their number below.
            let drawn = shown[i].min(40);
            let dot = (r * 0.42 / (drawn.max(4) as f64).sqrt()).min(r * 0.12);
            for k in 0..drawn {
                let (rho, a) = (((k as f64) + 0.5).sqrt() * dot * 1.9, k as f64 * 2.399_963);
                let _ = write!(
                    out,
                    "<circle cx='{:.1}' cy='{:.1}' r='{dot:.1}' class='copy'/>",
                    x + if drawn == 1 { 0.0 } else { rho * a.cos() },
                    y - r * 0.18 + if drawn == 1 { 0.0 } else { rho * a.sin() }
                );
            }
            text(&mut out, (x, y + r * 0.72), "copies", &shown[i].to_string());
            out.push_str("</g>");
            text(&mut out, (x, y - r - 14.0), "num", &format!("{} {}", app.lang.pick("nodo", "node"), i + 1));
        }
        if let Some(f) = flight {
            let mut k = 0.0;
            for (j, &copies) in m[f.node].iter().enumerate() {
                for _ in 0..copies {
                    let t = ease(f.t * 1.5 - k * 0.09);
                    k += 1.0;
                    let (x, y) = bezier(edge(f.node, j), t);
                    let _ = write!(
                        out,
                        "<circle cx='{x:.1}' cy='{y:.1}' r='{:.1}' class='fly c{story}'/>",
                        (r * 0.12).max(5.0)
                    );
                }
            }
        }
    }
    out
}
