//! Grothendieck completion of the monoid of dimensions (THM-001).
//!
//! A pair `(a, b)` stands for the formal difference `[F^a] - [F^b]`.

/// The defining relation: `(a, b) ~ (c, d)` iff `a + d + k = c + b + k` for some `k`.
///
/// The naturals are cancellative, so `k = 0` decides it. For a general monoid
/// the extra `k` cannot be dropped.
pub fn equivalent((a, b): (u32, u32), (c, d): (u32, u32)) -> bool {
    a + d == c + b
}

/// The isomorphism with the integers: the class of `(a, b)` is `a - b`.
pub fn class((a, b): (u32, u32)) -> i64 {
    i64::from(a) - i64::from(b)
}

/// The representative of the class of `(a, b)` with a zero in it.
pub fn reduced((a, b): (u32, u32)) -> (u32, u32) {
    let m = a.min(b);
    (a - m, b - m)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pairs(n: u32) -> impl Iterator<Item = (u32, u32)> {
        (0..=n).flat_map(move |a| (0..=n).map(move |b| (a, b)))
    }

    #[test]
    fn class_separates_exactly_the_equivalence_classes() {
        for x in pairs(8) {
            for y in pairs(8) {
                assert_eq!(equivalent(x, y), class(x) == class(y), "{x:?} {y:?}");
            }
        }
    }

    #[test]
    fn class_is_additive_and_reduction_keeps_it() {
        for x in pairs(6) {
            assert!(equivalent(x, reduced(x)));
            assert_eq!(reduced(x).0.min(reduced(x).1), 0);
            for y in pairs(6) {
                assert_eq!(class((x.0 + y.0, x.1 + y.1)), class(x) + class(y));
            }
        }
    }
}
