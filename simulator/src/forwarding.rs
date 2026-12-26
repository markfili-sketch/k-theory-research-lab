//! Forwarded copies on a network with two nodes (THM-024, EXP-006).
//!
//! `x[i]` copies wait at node `i`. Forwarding a copy at `i` removes it and puts
//! `m[i][j]` copies at each `j`. Two nonzero situations can reach a common one
//! iff they have the same class in `coker(I - M^T)`.

use std::collections::{BTreeMap, VecDeque};

pub type Situation = [i64; 2];
pub type Network = [[i64; 2]; 2];

/// Two networks with the same characteristic polynomial and different K0.
pub const A: Network = [[3, 2], [2, 1]];
pub const B: Network = [[4, 1], [1, 0]];

/// Largest total number of copies explored by [`meeting`].
pub const SEARCH_CAP: i64 = 60;

pub fn forward(m: &Network, x: Situation, i: usize) -> Option<Situation> {
    (x[i] > 0).then(|| {
        let mut y = [x[0] + m[i][0], x[1] + m[i][1]];
        y[i] -= 1;
        y
    })
}

/// `|det(I - M)|`, the number of classes.
pub fn order(m: &Network) -> i64 {
    ((1 - m[0][0]) * (1 - m[1][1]) - m[0][1] * m[1][0]).abs()
}

/// All `w` modulo `k` with `M w = w`: the weighted number of copies modulo `k`
/// never changes.
pub fn conserved_weights(m: &Network, k: i64) -> Vec<[i64; 2]> {
    (0..k)
        .flat_map(|u| (0..k).map(move |v| [u, v]))
        .filter(|w| (0..2).all(|i| (m[i][0] * w[0] + m[i][1] * w[1] - w[i]) % k == 0))
        .collect()
}

/// Equality in K0, decided by the conserved weights modulo `|det(I - M)|`.
pub fn same_class(m: &Network, x: Situation, y: Situation) -> bool {
    let k = order(m);
    assert!(k != 0, "det(I - M) = 0");
    conserved_weights(m, k).iter().all(|w| (w[0] * (x[0] - y[0]) + w[1] * (x[1] - y[1])) % k == 0)
}

/// Every situation with at most `cap` copies reachable from `start`, with the
/// node forwarded last and the situation before it.
fn reachable(m: &Network, start: Situation, cap: i64) -> BTreeMap<Situation, Option<(usize, Situation)>> {
    let mut seen = BTreeMap::from([(start, None)]);
    let mut queue = VecDeque::from([start]);
    while let Some(x) = queue.pop_front() {
        for i in 0..2 {
            if let Some(y) = forward(m, x, i)
                && y[0] + y[1] <= cap
                && !seen.contains_key(&y)
            {
                seen.insert(y, Some((i, x)));
                queue.push_back(y);
            }
        }
    }
    seen
}

pub struct Meeting {
    pub at: Situation,
    /// Nodes to forward, in order, for each of the two starts.
    pub steps: [Vec<usize>; 2],
}

/// The smallest common situation within [`SEARCH_CAP`] copies, found by search
/// and without using K0.
pub fn meeting(m: &Network, x: Situation, y: Situation) -> Option<Meeting> {
    let reach = [reachable(m, x, SEARCH_CAP), reachable(m, y, SEARCH_CAP)];
    let at = *reach[0].keys().filter(|z| reach[1].contains_key(*z)).min_by_key(|z| (z[0] + z[1], **z))?;
    let steps = reach.map(|r| {
        let (mut path, mut z) = (Vec::new(), at);
        while let Some((i, before)) = r[&z] {
            path.push(i);
            z = before;
        }
        path.reverse();
        path
    });
    Some(Meeting { at, steps })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn starts(max: i64, total: i64) -> Vec<Situation> {
        (0..=max)
            .flat_map(|u| (0..=max).map(move |v| [u, v]))
            .filter(|x| (1..=total).contains(&(x[0] + x[1])))
            .collect()
    }

    fn compare(m: &Network, starts: &[Situation]) -> (usize, usize) {
        let (mut yes, mut no) = (0, 0);
        for (i, &x) in starts.iter().enumerate() {
            for &y in &starts[i + 1..] {
                let met = meeting(m, x, y);
                assert_eq!(met.is_some(), same_class(m, x, y), "{m:?} {x:?} {y:?}");
                if let Some(z) = &met {
                    for (s, start) in [x, y].into_iter().enumerate() {
                        let end = z.steps[s].iter().try_fold(start, |c, &n| forward(m, c, n));
                        assert_eq!(end, Some(z.at));
                    }
                }
                if met.is_some() { yes += 1 } else { no += 1 }
            }
        }
        (yes, no)
    }

    #[test]
    fn same_counts_as_the_python_experiment() {
        assert_eq!(compare(&A, &starts(4, 4)), (19, 72));
        assert_eq!(compare(&B, &starts(4, 4)), (20, 71));
    }

    /// Every start that the interface allows.
    #[test]
    fn search_agrees_with_k0_on_all_offered_starts() {
        compare(&A, &starts(4, 8));
        compare(&B, &starts(4, 8));
    }

    #[test]
    fn same_spectrum_different_groups() {
        for m in [A, B] {
            assert_eq!(m[0][0] + m[1][1], 4);
            assert_eq!(m[0][0] * m[1][1] - m[0][1] * m[1][0], -1);
            assert_eq!(order(&m), 4);
        }
        // Weights modulo 2: four for (Z/2)^2, two for Z/4.
        assert_eq!(conserved_weights(&A, 2).len(), 4);
        assert_eq!(conserved_weights(&B, 2).len(), 2);
        // What the interface displays: parities for A, the total modulo 4 for B.
        assert!(conserved_weights(&A, 2).contains(&[1, 0]));
        assert!(conserved_weights(&A, 2).contains(&[0, 1]));
        assert!(conserved_weights(&B, 4).contains(&[1, 1]));
    }
}
