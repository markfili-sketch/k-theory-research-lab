//! EXP-008 (random networks), EXP-009 (real networks), EXP-010 (equal spectra).

use crate::linear::{corank, det3, minor3, smith2, smith3};
use crate::random::Random;
use std::collections::HashMap;
use std::path::Path;
use std::{fs, io, thread};

/// Cohen-Lenstra law: limit probability that the p-part needs exactly `k` generators.
pub fn law(p: u32, k: i32) -> f64 {
    let q = 1.0 / f64::from(p);
    let above: f64 = (k + 1..200).map(|i| 1.0 - q.powi(i)).product();
    let upto: f64 = (1..=k).map(|i| 1.0 - q.powi(i)).product();
    q.powi(k * k) * above / upto
}

pub const NODES: usize = 60;
pub const GRAPHS: usize = 20_000;
/// (label, edges expected among `total` pairs)
pub const DENSITIES: [(&str, usize, usize); 3] = [("0.5", 1, 2), ("0.1", 1, 10), ("2/60", 1, 30)];
pub const SMALL_PRIMES: [u32; 3] = [2, 3, 5];

/// After the run: density 0.1 again with twice the nodes (see README, EXP-008).
pub const FOLLOW_UP: usize = 120;

/// `counts[k]` = graphs with corank `k` (last entry: `k >= 4`), for each prime:
/// one table for each density, then the follow-up.
pub fn random_networks() -> Vec<[[usize; 5]; 3]> {
    let plans = DENSITIES.map(|(_, share, total)| (NODES, share, total));
    let plans = [plans[0], plans[1], plans[2], (FOLLOW_UP, 1, 10)];
    thread::scope(|s| {
        let jobs: Vec<_> = plans
            .into_iter()
            .enumerate()
            .map(|(seed, (nodes, share, total))| {
                s.spawn(move || {
                    let mut random = Random::new(800 + seed as u64);
                    let mut counts = [[0; 5]; 3];
                    for _ in 0..GRAPHS {
                        let edges: Vec<_> = (0..nodes * nodes)
                            .filter(|_| random.chance(share, total))
                            .map(|k| (k / nodes, k % nodes))
                            .collect();
                        for (row, p) in counts.iter_mut().zip(SMALL_PRIMES) {
                            row[corank(nodes, &edges, p).min(4)] += 1;
                        }
                    }
                    counts
                })
            })
            .collect();
        jobs.into_iter().map(|j| j.join().unwrap()).collect()
    })
}

pub const FILES: [&str; 4] = ["email-Eu-core", "wiki-Vote", "p2p-Gnutella08", "p2p-Gnutella04"];

pub struct Network {
    pub name: &'static str,
    pub nodes: usize,
    pub edges: Vec<(usize, usize)>,
    /// The number of each node in the original file.
    pub ids: Vec<usize>,
}

/// Three independent integer relations between the rows of `I - M` of email-Eu-core, by
/// original node number. Found after the run, by exact elimination; checked here exactly.
pub const EMAIL_RELATIONS: [&[(usize, i64)]; 3] =
    [&[(697, -1), (716, 1)], &[(697, -1), (763, 1)], &[(567, 1), (620, -1), (843, 1)]];

impl Network {
    /// True if the combination of rows of `I - M` is zero over the integers.
    pub fn is_relation(&self, terms: &[(usize, i64)]) -> bool {
        let mut sum = vec![0; self.nodes];
        for &(id, factor) in terms {
            let Ok(row) = self.ids.binary_search(&id) else {
                return false;
            };
            sum[row] += factor;
            for &(_, j) in self.edges.iter().filter(|e| e.0 == row) {
                sum[j] -= factor;
            }
        }
        sum.iter().all(|&x| x == 0)
    }

    pub fn without_loops(&self) -> Vec<(usize, usize)> {
        self.edges.iter().copied().filter(|(a, b)| a != b).collect()
    }
}

/// The largest strongly connected component of an edge list ("from to" per line).
pub fn read_network(dir: &Path, name: &'static str) -> io::Result<Network> {
    let text = fs::read_to_string(dir.join(format!("{name}.txt")))?;
    let mut pairs = vec![];
    for line in text.lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty()) {
        let mut ids = line.split_whitespace().map(|x| x.parse::<usize>().map_err(io::Error::other));
        match (ids.next(), ids.next()) {
            (Some(a), Some(b)) => pairs.push((a?, b?)),
            _ => return Err(io::Error::other(format!("{name}: bad line {line:?}"))),
        }
    }
    pairs.sort_unstable();
    pairs.dedup();
    let size = pairs.iter().map(|&(a, b)| a.max(b) + 1).max().unwrap_or(0);
    let component = largest_component(size, &pairs);
    let mut index = vec![usize::MAX; size];
    for (k, &v) in component.iter().enumerate() {
        index[v] = k;
    }
    let edges =
        pairs.iter().map(|&(a, b)| (index[a], index[b])).filter(|&(a, b)| a != usize::MAX && b != usize::MAX).collect();
    Ok(Network { name, nodes: component.len(), edges, ids: component })
}

/// Kosaraju's algorithm, without recursion.
fn largest_component(n: usize, edges: &[(usize, usize)]) -> Vec<usize> {
    let mut out = vec![vec![]; n];
    let mut back = vec![vec![]; n];
    for &(a, b) in edges {
        out[a].push(b);
        back[b].push(a);
    }
    let mut seen = vec![false; n];
    let mut order = vec![];
    for start in 0..n {
        let mut stack = vec![(start, 0)];
        if std::mem::replace(&mut seen[start], true) {
            continue;
        }
        while let Some((v, next)) = stack.pop() {
            if let Some(&w) = out[v].get(next) {
                stack.push((v, next + 1));
                if !std::mem::replace(&mut seen[w], true) {
                    stack.push((w, 0));
                }
            } else {
                order.push(v);
            }
        }
    }
    let mut best = vec![];
    for &start in order.iter().rev() {
        if !std::mem::replace(&mut seen[start], false) {
            continue;
        }
        let (mut component, mut k) = (vec![start], 0);
        while k < component.len() {
            for &w in &back[component[k]] {
                if std::mem::replace(&mut seen[w], false) {
                    component.push(w);
                }
            }
            k += 1;
        }
        if component.len() > best.len() {
            best = component;
        }
    }
    best.sort_unstable();
    best
}

pub fn primes_below(limit: u32) -> Vec<u32> {
    (2..limit).filter(|p| (2..*p).take_while(|d| d * d <= *p).all(|d| p % d != 0)).collect()
}

/// `c_p` for every prime below 100, one row per network.
pub fn real_networks(networks: &[Network]) -> Vec<Vec<usize>> {
    let primes = primes_below(100);
    let jobs: Vec<_> = (0..networks.len()).flat_map(|n| (0..primes.len()).map(move |k| (n, k))).collect();
    let values = parallel(jobs.len(), |j| {
        let (n, k) = jobs[j];
        corank(networks[n].nodes, &networks[n].edges, primes[k])
    });
    values.chunks(primes.len()).map(<[usize]>::to_vec).collect()
}

pub const COPIES: usize = 200;

/// Coranks at 2 and 3 of copies with the same in- and out-degrees.
pub fn randomized_copies(network: &Network) -> Vec<[usize; 2]> {
    parallel(COPIES, |k| {
        let edges = swap_edges(network.nodes, &network.edges, &mut Random::new(900 + k as u64));
        [2, 3].map(|p| corank(network.nodes, &edges, p))
    })
}

fn swap_edges(n: usize, edges: &[(usize, usize)], random: &mut Random) -> Vec<(usize, usize)> {
    let mut edges = edges.to_vec();
    let mut present = vec![false; n * n];
    for &(a, b) in &edges {
        present[a * n + b] = true;
    }
    for _ in 0..10 * edges.len() {
        let (i, j) = (random.below(edges.len()), random.below(edges.len()));
        let ((a, b), (c, d)) = (edges[i], edges[j]);
        if !present[a * n + d] && !present[c * n + b] {
            for (x, y, now) in [(a, b, false), (c, d, false), (a, d, true), (c, b, true)] {
                present[x * n + y] = now;
            }
            edges[i] = (a, d);
            edges[j] = (c, b);
        }
    }
    edges
}

fn parallel<T: Send + Default + Clone>(count: usize, work: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let threads = thread::available_parallelism().map_or(1, usize::from).min(count.max(1));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut out = vec![T::default(); count];
    thread::scope(|s| {
        let jobs: Vec<_> = (0..threads)
            .map(|_| {
                s.spawn(|| {
                    let mut mine = vec![];
                    loop {
                        let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if k >= count {
                            return mine;
                        }
                        mine.push((k, work(k)));
                    }
                })
            })
            .collect();
        for (k, value) in jobs.into_iter().flat_map(|j| j.join().unwrap()) {
            out[k] = value;
        }
    });
    out
}

/// For each largest entry `N`: networks, spectra, spectra with at least two groups.
pub type Census = Vec<(i64, usize, usize, usize)>;

struct Spectra {
    networks: usize,
    split: usize,
    groups: HashMap<[i64; 3], (Vec<i64>, bool)>,
}

impl Spectra {
    fn new() -> Self {
        Self { networks: 0, split: 0, groups: HashMap::new() }
    }

    fn add(&mut self, spectrum: [i64; 3], group: &[i64]) {
        self.networks += 1;
        let entry = self.groups.entry(spectrum).or_insert_with(|| (group.to_vec(), false));
        if !entry.1 && entry.0 != group {
            entry.1 = true;
            self.split += 1;
        }
    }
}

pub fn spectra2(limit: i64) -> Census {
    let mut all = Spectra::new();
    let mut out = vec![];
    for top in 1..=limit {
        for a in 0..=top {
            for b in 1..=top {
                for c in 1..=top {
                    for d in 0..=top {
                        // Strongly connected: b, c >= 1. A single cycle has two edges.
                        if a.max(b).max(c).max(d) == top && a + b + c + d > 2 {
                            all.add([a + d, a * d - b * c, 0], &smith2([[1 - a, -b], [-c, 1 - d]]));
                        }
                    }
                }
            }
        }
        out.push((top, all.networks, all.groups.len(), all.split));
    }
    out
}

pub fn spectra3(limit: i64) -> Census {
    let mut all = Spectra::new();
    let mut out = vec![];
    for top in 1..=limit {
        let base = top + 1;
        for code in 0..base.pow(9) {
            let mut m = [[0; 3]; 3];
            let mut rest = code;
            for x in m.iter_mut().flatten() {
                *x = rest % base;
                rest /= base;
            }
            let entries = m.iter().flatten();
            if entries.clone().max() != Some(&top) || entries.sum::<i64>() <= 3 || !connected3(&m) {
                continue;
            }
            let trace = m[0][0] + m[1][1] + m[2][2];
            let second = (0..3).map(|i| minor3(&m, i, i)).sum();
            let mut shifted = m;
            for (k, x) in shifted.iter_mut().flatten().enumerate() {
                *x = i64::from(k % 4 == 0) - *x;
            }
            all.add([trace, second, det3(&m)], &smith3(&shifted));
        }
        out.push((top, all.networks, all.groups.len(), all.split));
    }
    out
}

fn connected3(m: &[[i64; 3]; 3]) -> bool {
    let go = |i: usize, j: usize| m[i][j] > 0 || (m[i][3 - i - j] > 0 && m[3 - i - j][j] > 0);
    (0..3).all(|i| (0..3).all(|j| i == j || go(i, j)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn law_is_a_probability() {
        for p in [2, 3, 5] {
            assert!(((0..12).map(|k| law(p, k)).sum::<f64>() - 1.0).abs() < 1e-12);
        }
        assert!((law(2, 0) - 0.288_788_095).abs() < 1e-8);
    }

    #[test]
    fn component_of_a_small_graph() {
        // 0 -> 1 -> 2 -> 0 with a tail 2 -> 3 and a separate pair 4 <-> 5.
        let edges = [(0, 1), (1, 2), (2, 0), (2, 3), (4, 5), (5, 4)];
        assert_eq!(largest_component(6, &edges), [0, 1, 2]);
    }

    #[test]
    fn swaps_keep_the_degrees() {
        let mut random = Random::new(3);
        let mut edges: Vec<_> = (0..60).map(|_| (random.below(12), random.below(12))).collect();
        edges.sort_unstable();
        edges.dedup();
        let swapped = swap_edges(12, &edges, &mut random);
        assert_ne!(edges, swapped);
        for side in [|e: &(usize, usize)| e.0, |e: &(usize, usize)| e.1] {
            let degrees = |list: &[(usize, usize)]| {
                (0..12).map(|v| list.iter().filter(|e| side(e) == v).count()).collect::<Vec<_>>()
            };
            assert_eq!(degrees(&edges), degrees(&swapped));
        }
        let mut distinct = swapped.clone();
        distinct.sort_unstable();
        distinct.dedup();
        assert_eq!(distinct.len(), swapped.len());
    }

    #[test]
    fn the_two_networks_of_thm_024_are_a_split_spectrum() {
        // Largest entry 4: (3 2; 2 1) and (4 1; 1 0) share trace 4 and determinant -1.
        let mut s = Spectra::new();
        s.add([4, -1, 0], &smith2([[-2, -2], [-2, 0]]));
        s.add([4, -1, 0], &smith2([[-3, -1], [-1, 1]]));
        assert_eq!((s.networks, s.split), (2, 1));
    }

    /// EXP-009 on a small invented graph, with no download. By hand, with `e` the class of a node:
    /// 697, 716, 763 give e5 = 0; 567 gives e843 = 0; 843 and 620 give e290 = 0; then 290 gives
    /// e567 = 0 and 5 gives e697 + e716 + e763 + e620 = 0. So the group is Z^3.
    /// Without loops all nodes but 5 have the class g of 290 or that of 5; e290 = e5 + e567 gives
    /// e5 = 0, and then 5 gives 2g = 0. So the group is Z/2.
    #[test]
    fn exp009_on_a_small_graph_with_loops() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests-data");
        let network = read_network(&dir, "small-email").unwrap();
        assert_eq!(network.ids, [5, 290, 567, 620, 697, 716, 763, 843]);
        assert_eq!(network.edges.len(), 18);
        assert!(EMAIL_RELATIONS.iter().all(|r| network.is_relation(r)));
        assert!(!network.is_relation(&[(567, 1), (620, -1)]));
        assert!(!network.is_relation(&[(1, 1)]));
        assert_eq!(real_networks(&[network]), [vec![3; 25]]);
        let network = read_network(&dir, "small-email").unwrap();
        let bare = network.without_loops();
        assert_eq!(bare.len(), 13);
        assert_eq!([2, 3, 5, 7, 97].map(|p| corank(network.nodes, &bare, p)), [1, 0, 0, 0, 0]);
    }
}
