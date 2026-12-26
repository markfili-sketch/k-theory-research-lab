//! Coranks modulo a prime, and Smith invariants of small matrices.

/// `dim ker(I - M^T mod p)` for the graph with `n` nodes and the given edges.
/// The transpose has the same rank, so the rows of `I - M` are eliminated.
/// Nodes with few edges go first: renaming nodes keeps the rank, and the matrix
/// stays sparse for longer.
pub fn corank(n: usize, edges: &[(usize, usize)], p: u32) -> usize {
    let mut degree = vec![0; n];
    for &(i, j) in edges {
        degree[i] += 1;
        degree[j] += 1;
    }
    let mut order: Vec<_> = (0..n).collect();
    order.sort_by_key(|&v| degree[v]);
    let mut place = vec![0; n];
    for (k, &v) in order.iter().enumerate() {
        place[v] = k;
    }
    let edges: Vec<_> = edges.iter().map(|&(i, j)| (place[i], place[j])).collect();
    if p == 2 { corank_two(n, &edges) } else { corank_odd(n, &edges, p) }
}

fn corank_two(n: usize, edges: &[(usize, usize)]) -> usize {
    let words = n.div_ceil(64);
    let mut rows = vec![0u64; n * words];
    for (i, j) in (0..n).map(|i| (i, i)).chain(edges.iter().copied()) {
        rows[i * words + j / 64] ^= 1 << (j % 64);
    }
    let mut rank = 0;
    for c in 0..n {
        let bit = |rows: &[u64], i: usize| rows[i * words + c / 64] >> (c % 64) & 1 == 1;
        let Some(pivot) = (rank..n).find(|&i| bit(&rows, i)) else {
            continue;
        };
        swap_rows(&mut rows, words, rank, pivot);
        let (top, below) = rows.split_at_mut((rank + 1) * words);
        let head = &top[rank * words..];
        for row in below.chunks_exact_mut(words) {
            if row[c / 64] >> (c % 64) & 1 == 1 {
                for (x, y) in row.iter_mut().zip(head) {
                    *x ^= y;
                }
            }
        }
        rank += 1;
    }
    n - rank
}

fn corank_odd(n: usize, edges: &[(usize, usize)], p: u32) -> usize {
    assert!(p < 256, "entries must fit after one multiplication");
    let mut rows = vec![0u16; n * n];
    for i in 0..n {
        rows[i * n + i] = 1;
    }
    for &(i, j) in edges {
        let x = &mut rows[i * n + j];
        *x = (*x + p as u16 - 1) % p as u16;
    }
    let mut rank = 0;
    for c in 0..n {
        let Some(pivot) = (rank..n).find(|&i| rows[i * n + c] != 0) else {
            continue;
        };
        swap_rows(&mut rows, n, rank, pivot);
        let (top, below) = rows.split_at_mut((rank + 1) * n);
        let head = &mut top[rank * n..];
        let inverse = power(u64::from(head[c]), u64::from(p) - 2, u64::from(p)) as u32;
        for x in &mut head[c..] {
            *x = (u32::from(*x) * inverse % p) as u16;
        }
        for row in below.chunks_exact_mut(n) {
            if row[c] != 0 {
                subtract(&mut row[c..], &head[c..], p);
            }
        }
        rank += 1;
    }
    n - rank
}

/// `row -= row[0] * head`, with Barrett reduction so that the loop is vectorized.
fn subtract(row: &mut [u16], head: &[u16], p: u32) {
    let factor = p - u32::from(row[0]);
    let magic = (1 << 16) / p;
    for (x, &y) in row.iter_mut().zip(head) {
        let v = u32::from(*x) + factor * u32::from(y);
        let r = v - ((v * magic) >> 16) * p;
        *x = if r >= p { r - p } else { r } as u16;
    }
}

fn swap_rows<T: Copy>(rows: &mut [T], width: usize, a: usize, b: usize) {
    if a != b {
        let (low, high) = rows.split_at_mut(b * width);
        low[a * width..][..width].swap_with_slice(&mut high[..width]);
    }
}

pub fn power(mut base: u64, mut exponent: u64, modulus: u64) -> u64 {
    let mut out = 1 % modulus;
    base %= modulus;
    while exponent > 0 {
        if exponent & 1 == 1 {
            out = out * base % modulus;
        }
        base = base * base % modulus;
        exponent >>= 1;
    }
    out
}

pub fn gcd(a: i64, b: i64) -> i64 {
    if b == 0 { a.abs() } else { gcd(b, a % b) }
}

/// Invariant factors of a 2x2 integer matrix, from gcds of minors; 0 is a free summand.
pub fn smith2(m: [[i64; 2]; 2]) -> [i64; 2] {
    let d1 = m.iter().flatten().fold(0, |g, &x| gcd(g, x));
    let d2 = (m[0][0] * m[1][1] - m[0][1] * m[1][0]).abs();
    [d1, if d1 == 0 { 0 } else { d2 / d1 }]
}

/// The four entries of `m` outside row `i` and column `j`, as a determinant.
pub fn minor3(m: &[[i64; 3]; 3], i: usize, j: usize) -> i64 {
    let r = [(i + 1) % 3, (i + 2) % 3];
    let c = [(j + 1) % 3, (j + 2) % 3];
    m[r[0]][c[0]] * m[r[1]][c[1]] - m[r[0]][c[1]] * m[r[1]][c[0]]
}

pub fn det3(m: &[[i64; 3]; 3]) -> i64 {
    (0..3).map(|j| m[0][j] * minor3(m, 0, j)).sum()
}

pub fn smith3(m: &[[i64; 3]; 3]) -> [i64; 3] {
    let d1 = m.iter().flatten().fold(0, |g, &x| gcd(g, x));
    let d2 = (0..9).fold(0, |g, k| gcd(g, minor3(m, k / 3, k % 3)));
    let d3 = det3(m).abs();
    let step = |a: i64, b: i64| if b == 0 { 0 } else { a / b };
    [d1, step(d2, d1), step(d3, d2)]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::random::Random;

    /// Corank by counting the kernel, for matrices small enough to list all vectors.
    fn by_counting(n: usize, edges: &[(usize, usize)], p: u32) -> usize {
        let total = (p as usize).pow(n as u32);
        let mut kernel = 0;
        for code in 0..total {
            let v: Vec<u32> = (0..n).map(|k| (code / (p as usize).pow(k as u32)) as u32 % p).collect();
            let mut image = v.clone();
            for &(i, j) in edges {
                image[i] = (image[i] + (p - 1) * v[j]) % p;
            }
            kernel += usize::from(image.iter().all(|&x| x == 0));
        }
        (0..=n).find(|&k| (p as usize).pow(k as u32) == kernel).unwrap()
    }

    #[test]
    fn elimination_agrees_with_counting() {
        let mut random = Random::new(1);
        for p in [2, 3, 5, 7] {
            for _ in 0..60 {
                let n = 1 + random.below(4);
                let edges: Vec<_> = (0..random.below(3 * n + 1)).map(|_| (random.below(n), random.below(n))).collect();
                assert_eq!(corank(n, &edges, p), by_counting(n, &edges, p), "{n} {edges:?} mod {p}");
            }
        }
    }

    #[test]
    fn barrett_is_exact() {
        for p in (3u32..256).filter(|p| (2..*p).all(|d| p % d != 0)) {
            for a in 0..p {
                for f in 1..p {
                    let mut row = [(p - f) as u16, a as u16];
                    subtract(&mut row, &[1, (p - 1) as u16], p);
                    assert_eq!(u32::from(row[1]), (a + f * (p - 1)) % p);
                    assert_eq!(row[0], 0);
                }
            }
        }
    }

    #[test]
    fn corank_agrees_with_smith_invariants() {
        // The networks of THM-024: (Z/2)^2 and Z/4, and random small ones.
        assert_eq!(smith2([[1 - 3, -2], [-2, 1 - 1]]), [2, 2]);
        assert_eq!(smith2([[1 - 4, -1], [-1, 1]]), [1, 4]);
        let mut random = Random::new(2);
        for _ in 0..500 {
            let mut m = [[0i64; 3]; 3];
            let mut edges = vec![];
            for (k, x) in m.iter_mut().flatten().enumerate() {
                let copies = random.below(5);
                *x = i64::from(k % 4 == 0) - copies as i64;
                edges.extend(std::iter::repeat_n((k / 3, k % 3), copies));
            }
            for p in [2, 3, 5, 7] {
                let expected = smith3(&m).iter().filter(|&&d| d % i64::from(p) == 0).count();
                assert_eq!(corank(3, &edges, p), expected);
            }
        }
    }
}
