//! EXP-011 (K0(F_2[C_l]) for primes l) and EXP-012 (semisimple rings with N elements).

use crate::linear::power;

pub const LIMIT: usize = 10_000_000;
/// Artin's constant, the product of 1 - 1/(p(p-1)) over all primes.
pub const ARTIN: f64 = 0.373_955_813_6;

/// Smallest prime factor of every number up to `limit`.
pub fn smallest_factors(limit: usize) -> Vec<u32> {
    let mut spf = vec![0u32; limit + 1];
    for i in 2..=limit {
        if spf[i] == 0 {
            for j in (i..=limit).step_by(i) {
                if spf[j] == 0 {
                    spf[j] = i as u32;
                }
            }
        }
    }
    spf
}

/// Multiplicative order of 2 modulo the odd prime `l`.
fn order_of_two(l: usize, spf: &[u32]) -> usize {
    let mut order = l - 1;
    let mut rest = l - 1;
    while rest > 1 {
        let q = spf[rest] as usize;
        rest /= q;
        if order % q == 0 && power(2, (order / q) as u64, l as u64) == 1 {
            order /= q;
        }
    }
    order
}

/// Points 10^k, 2*10^k, 5*10^k, ... where running values are stored.
pub fn stops(from: usize, limit: usize) -> Vec<usize> {
    let mut out = vec![];
    let mut decade = 1;
    while decade <= limit {
        out.extend([10, 13, 16, 20, 25, 32, 40, 50, 63, 80].map(|m| m * decade / 10));
        decade *= 10;
    }
    out.retain(|&x| x >= from && x <= limit);
    out.push(limit);
    out.sort_unstable();
    out.dedup();
    out
}

pub struct Artin {
    /// (bound, odd primes below or equal, how many have rank 2)
    pub running: Vec<(usize, usize, usize)>,
    /// `index[i]` = primes with `(l-1)/ord = i`, for `i < 10`; index 0 collects the rest.
    pub index: [usize; 10],
}

pub fn artin(limit: usize, spf: &[u32]) -> Artin {
    let marks = stops(100, limit);
    let (mut primes, mut small, mut next) = (0, 0, 0);
    let mut out = Artin { running: vec![], index: [0; 10] };
    for l in 3..=limit {
        if spf[l] as usize == l {
            let index = (l - 1) / order_of_two(l, spf);
            primes += 1;
            small += usize::from(index == 1);
            out.index[if index < 10 { index } else { 0 }] += 1;
        }
        if l == marks[next] {
            out.running.push((l, primes, small));
            next += 1;
        }
    }
    out
}

/// Number of semisimple rings with `p^e` elements, for `e <= top`:
/// multisets of blocks `M_m(F_{p^k})`, of weight `k m^2`.
pub fn prime_power_counts(top: usize) -> Vec<u64> {
    let mut ways = vec![0; top + 1];
    ways[0] = 1;
    for m in (1..).take_while(|m| m * m <= top) {
        for weight in (m * m..=top).step_by(m * m) {
            for e in weight..=top {
                ways[e] += ways[e - weight];
            }
        }
    }
    ways
}

/// (N, mean of the counts up to N)
pub fn ring_means(limit: usize, spf: &[u32]) -> Vec<(usize, f64)> {
    let ways = prime_power_counts(64);
    let marks = stops(10, limit);
    let (mut sum, mut next) = (0u64, 0);
    let mut out = vec![];
    for n in 1..=limit {
        sum += ring_count(n, spf, &ways);
        if n == marks[next] {
            out.push((n, sum as f64 / n as f64));
            next += 1;
        }
    }
    out
}

pub fn ring_count(mut n: usize, spf: &[u32], ways: &[u64]) -> u64 {
    let mut count = 1;
    while n > 1 {
        let (p, mut e) = (spf[n] as usize, 0);
        while n % p == 0 {
            n /= p;
            e += 1;
        }
        count *= ways[e];
    }
    count
}

fn zeta(s: i32) -> f64 {
    // Direct sum, then the first terms of the Euler-Maclaurin tail.
    let n = 1000.0f64;
    let head: f64 = (1..1000).map(|k| f64::from(k).powi(-s)).sum();
    let s = f64::from(s);
    head + n.powf(1.0 - s) / (s - 1.0) + n.powf(-s) / 2.0 + s * n.powf(-s - 1.0) / 12.0
}

/// Limit of the mean: the product of zeta(k m^2) over k m^2 >= 2.
pub fn ring_limit() -> f64 {
    let mut product = 1.0;
    for weight in 2..=80 {
        let repeats = (1..=8).filter(|m| weight % (m * m) == 0).count() as i32;
        product *= zeta(weight).powi(repeats);
    }
    product
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Orbits of `x -> 2x` on Z/n: the irreducible factors of X^n - 1 over F_2.
    fn cosets(n: usize) -> usize {
        let mut seen = vec![false; n];
        let mut orbits = 0;
        for start in 0..n {
            if !seen[start] {
                orbits += 1;
                let mut x = start;
                while !seen[x] {
                    seen[x] = true;
                    x = 2 * x % n;
                }
            }
        }
        orbits
    }

    #[test]
    fn rank_formula_agrees_with_cosets() {
        let spf = smallest_factors(2000);
        for l in (3..2000).filter(|&l| spf[l] as usize == l) {
            assert_eq!(1 + (l - 1) / order_of_two(l, &spf), cosets(l));
        }
    }

    #[test]
    fn ring_counts_agree_with_oeis_a038538() {
        let known = [1, 1, 1, 2, 1, 1, 1, 3, 2, 1, 1, 2, 1, 1, 1, 6, 1, 2, 1, 2, 1, 1, 1, 3, 2, 1, 3, 2, 1, 1, 1, 8];
        let (spf, ways) = (smallest_factors(1008), prime_power_counts(10));
        for (k, &count) in known.iter().enumerate() {
            assert_eq!(ring_count(k + 1, &spf, &ways), count);
        }
        assert_eq!(ring_count(64, &spf, &ways), 13);
        assert_eq!(ring_count(81, &spf, &ways), 6);
        assert_eq!(ring_count(1008, &spf, &ways), 12);
    }

    #[test]
    fn constants() {
        assert!((zeta(2) - std::f64::consts::PI.powi(2) / 6.0).abs() < 1e-12);
        assert!((ring_limit() - 2.499_616).abs() < 1e-6);
        let product: f64 = smallest_factors(2_000_000)
            .iter()
            .enumerate()
            .filter(|&(n, &p)| n > 1 && p as usize == n)
            .map(|(p, _)| 1.0 - 1.0 / (p as f64 * (p as f64 - 1.0)))
            .product();
        assert!((product - ARTIN).abs() < 1e-7);
    }
}
