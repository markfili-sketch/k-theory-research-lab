//! K0 of `R = M_{n_1}(F) x ... x M_{n_r}(F)` for a field `F` (THM-003, 004, 006, 007).
//!
//! The simple left modules are the columns `S_i = F^{n_i}`, and `K0(R)` is
//! `Z^r` with basis `[S_1], ..., [S_r]`.

/// The class of `R` as a module over itself: `M_n(F)` is a sum of `n` columns.
pub fn regular_class(ring: &[usize]) -> Vec<i64> {
    ring.iter().map(|&n| n as i64).collect()
}

/// Dimension over `F` of the class with the given coordinates.
pub fn dimension(ring: &[usize], class: &[i64]) -> i64 {
    ring.iter().zip(class).map(|(&n, &c)| n as i64 * c).sum()
}

/// A class comes from a module iff no coordinate is negative.
pub fn is_module(class: &[i64]) -> bool {
    class.iter().all(|&c| c >= 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Rank over the field with `p` elements, by elimination.
    fn rank(mut rows: Vec<Vec<u32>>, p: u32) -> usize {
        let (mut r, cols) = (0, rows.first().map_or(0, Vec::len));
        for c in 0..cols {
            let Some(pivot) = (r..rows.len()).find(|&i| rows[i][c] != 0) else {
                continue;
            };
            rows.swap(r, pivot);
            let inv = (1..p).find(|x| x * rows[r][c] % p == 1).unwrap();
            let row: Vec<u32> = rows[r].iter().map(|x| x * inv % p).collect();
            rows[r] = row.clone();
            for (i, other) in rows.iter_mut().enumerate() {
                if i != r {
                    let f = other[c];
                    for (x, y) in other.iter_mut().zip(&row) {
                        *x = (*x + (p - f) * y) % p;
                    }
                }
            }
            r += 1;
        }
        r
    }

    /// `E11 * m` for an `n x n` matrix stored by rows: keep the first row.
    fn corner(n: usize, m: &[u32]) -> Vec<u32> {
        (0..n * n).map(|k| if k < n { m[k] } else { 0 }).collect()
    }

    /// The coordinate of a left ideal M of `M_n(F_p)` is `dim E11 M`, computed
    /// here by linear algebra and compared with the formulas above.
    #[test]
    fn coordinates_agree_with_ranks() {
        for p in [2, 3, 5, 7] {
            for n in 1..=4 {
                let unit = |k| (0..n * n).map(|j| u32::from(j == k)).collect::<Vec<_>>();
                let regular: Vec<_> = (0..n * n).map(unit).collect();
                let column: Vec<_> = (0..n).map(|i| unit(i * n)).collect();
                for (span, class) in [(regular, regular_class(&[n])[0]), (column, 1)] {
                    let cut = span.iter().map(|m| corner(n, m)).collect();
                    assert_eq!(rank(cut, p) as i64, class);
                    assert_eq!(rank(span, p) as i64, dimension(&[n], &[class]));
                }
            }
        }
    }

    #[test]
    fn field_times_two_by_two_matrices() {
        // The worked example of EXP-004 and of `thetaFM2` in Lean.
        assert_eq!(regular_class(&[1, 2]), [1, 2]);
        assert_eq!(dimension(&[1, 2], &[1, 2]), 5);
        assert!(is_module(&[0, 1]) && !is_module(&[1, -1]));
    }
}
