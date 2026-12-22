/-
K-Theory Research Lab — invertible ideals of an arbitrary commutative ring, and EX-001.

* `invertible_of_mul_eq_span`: if `I J = (a)` with `a` a non-zero-divisor, then `I` is an
  invertible module (no domain hypothesis).
* `sqrtNegFive_torsion`: `[(2, 1 + √-5)] - [R]` is an element of order exactly 2 in
  `K₀(ℤ[√-5])` (EX-001), so a class of projectives is not determined by its rank.
-/
import KTheoryLab.Dedekind
import Mathlib.NumberTheory.Zsqrtd.Basic

universe u

namespace KTheoryLab

open CommRing (Pic)
open scoped nonZeroDivisors

section General

variable {R : Type u} [CommRing R]

/-- An ideal `I` with `I J = (a)`, `a` a non-zero-divisor, is an invertible module. -/
theorem invertible_of_mul_eq_span {I J : Ideal R} {a : R} (ha : a ∈ R⁰)
    (h : I * J = Ideal.span {a}) : Module.Invertible R I := by
  let K := FractionRing R
  have hau : IsUnit (algebraMap R K a) := IsLocalization.map_units K (⟨a, ha⟩ : R⁰)
  obtain ⟨b, hb⟩ := hau.exists_right_inv
  have h1 : (I : FractionalIdeal R⁰ K) * (J * FractionalIdeal.spanSingleton R⁰ b) = 1 := by
    rw [← mul_assoc, ← FractionalIdeal.coeIdeal_mul, h, FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.spanSingleton_mul_spanSingleton, hb, FractionalIdeal.spanSingleton_one]
  let U : (Submodule R K)ˣ := FractionalIdeal.unitsMulEquivSubmodule (Units.mkOfMulEqOne _ _ h1)
  let e : I ≃ₗ[R] U.val := (Submodule.equivMapOfInjective (Algebra.linearMap R K)
    (IsFractionRing.injective R K) I).trans (LinearEquiv.ofEq _ _ rfl)
  exact .congr e.symm

/-- `R ≅ (a)` for a non-zero-divisor `a`. -/
noncomputable def equivSpanSingleton {I : Ideal R} {a : R} (ha : a ∈ R⁰)
    (h : I = Ideal.span {a}) : R ≃ₗ[R] I :=
  (LinearEquiv.ofInjective (LinearMap.toSpanSingleton R R a) (fun x y hxy =>
    (mul_cancel_right_mem_nonZeroDivisors ha).mp hxy)).trans
    (LinearEquiv.ofEq _ _ (by rw [h, LinearMap.range_toSpanSingleton]))

/-- Two ideals with `aI = bJ`, `a, b` non-zero-divisors, are isomorphic modules. -/
noncomputable def equivOfMulEq {I J : Ideal R} {a b : R} (ha : a ∈ R⁰) (hb : b ∈ R⁰)
    (h : Submodule.map (LinearMap.mulLeft R a) I = Submodule.map (LinearMap.mulLeft R b) J) :
    I ≃ₗ[R] J :=
  have inj : ∀ {c : R}, c ∈ R⁰ → Function.Injective (LinearMap.mulLeft R c) := fun hc x y hxy =>
    (mul_cancel_left_mem_nonZeroDivisors hc).mp hxy
  (Submodule.equivMapOfInjective _ (inj ha) I).trans <| (LinearEquiv.ofEq _ _ h).trans
    (Submodule.equivMapOfInjective _ (inj hb) J).symm

end General

section SqrtNegFive

/-- The ideal `(2, 1 + √-5)`. -/
def idealTwo : Ideal (ℤ√(-5)) := Ideal.span {⟨2, 0⟩, ⟨1, 1⟩}

/-- The ideal `(3, 1 - √-5)`. -/
def idealThree : Ideal (ℤ√(-5)) := Ideal.span {⟨3, 0⟩, ⟨1, -1⟩}

theorem idealTwo_mul_idealThree : idealTwo * idealThree = Ideal.span {(⟨1, -1⟩ : ℤ√(-5))} := by
  rw [idealTwo, idealThree, Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (rfl | rfl | rfl | rfl) <;> rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    · exact ⟨⟨1, 1⟩, by ext <;> simp⟩
    · exact ⟨⟨2, 0⟩, by ext <;> simp⟩
    · exact ⟨⟨-2, 1⟩, by ext <;> simp⟩
    · exact ⟨⟨1, 1⟩, by ext <;> simp⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h1 : (⟨2, 0⟩ * ⟨3, 0⟩ : ℤ√(-5)) ∈ Ideal.span
      {(⟨2, 0⟩ * ⟨3, 0⟩ : ℤ√(-5)), ⟨2, 0⟩ * ⟨1, -1⟩, ⟨1, 1⟩ * ⟨3, 0⟩, ⟨1, 1⟩ * ⟨1, -1⟩} :=
      Ideal.subset_span (by simp)
    have h2 : (⟨2, 0⟩ * ⟨1, -1⟩ : ℤ√(-5)) ∈ Ideal.span
      {(⟨2, 0⟩ * ⟨3, 0⟩ : ℤ√(-5)), ⟨2, 0⟩ * ⟨1, -1⟩, ⟨1, 1⟩ * ⟨3, 0⟩, ⟨1, 1⟩ * ⟨1, -1⟩} :=
      Ideal.subset_span (by simp)
    have h3 : (⟨1, 1⟩ * ⟨3, 0⟩ : ℤ√(-5)) ∈ Ideal.span
      {(⟨2, 0⟩ * ⟨3, 0⟩ : ℤ√(-5)), ⟨2, 0⟩ * ⟨1, -1⟩, ⟨1, 1⟩ * ⟨3, 0⟩, ⟨1, 1⟩ * ⟨1, -1⟩} :=
      Ideal.subset_span (by simp)
    have h := sub_mem (add_mem h3 (add_mem h2 h2)) h1
    convert h using 1
    ext <;> simp

theorem isCoprime_two_three : IsCoprime idealTwo idealThree := by
  rw [Ideal.isCoprime_iff_exists]
  refine ⟨-⟨2, 0⟩, neg_mem (Ideal.subset_span (by simp)), ⟨3, 0⟩, Ideal.subset_span (by simp), ?_⟩
  ext <;> simp

theorem one_sub_mem : (⟨1, -1⟩ : ℤ√(-5)) ∈ (ℤ√(-5))⁰ := by
  rw [mem_nonZeroDivisors_iff_right]
  rintro ⟨x, y⟩ h
  have h1 := congrArg Zsqrtd.re h
  have h2 := congrArg Zsqrtd.im h
  simp at h1 h2
  ext <;> simp <;> omega

theorem two_mem : (⟨2, 0⟩ : ℤ√(-5)) ∈ (ℤ√(-5))⁰ := by
  rw [mem_nonZeroDivisors_iff_right]
  rintro ⟨x, y⟩ h
  have h1 := congrArg Zsqrtd.re h
  have h2 := congrArg Zsqrtd.im h
  simp at h1 h2
  ext <;> simp <;> omega

/-- `(1 - √-5) · (2, 1 + √-5) = 2 · (3, 1 - √-5)`, so the two ideals are isomorphic. -/
noncomputable def idealTwoEquivThree : idealTwo ≃ₗ[ℤ√(-5)] idealThree :=
  equivOfMulEq one_sub_mem two_mem (by
    rw [idealTwo, idealThree, Ideal.span, Ideal.span, Submodule.map_span, Submodule.map_span,
      Set.image_pair, Set.image_pair, Set.pair_comm]
    congr 2)

instance : Module.Invertible (ℤ√(-5)) idealTwo :=
  invertible_of_mul_eq_span one_sub_mem idealTwo_mul_idealThree

/-- Elements `x + y√-5` of `(2, 1 + √-5)` have `x ≡ y mod 2`. -/
theorem idealTwo_parity {z : ℤ√(-5)} (hz : z ∈ idealTwo) : ∃ k, z.re - z.im = 2 * k := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hz
  refine ⟨a.re - a.im - 3 * b.im, ?_⟩
  simp
  ring

/-- `(2, 1 + √-5)` is not principal: a generator would have norm dividing `4` and `6`. -/
theorem idealTwo_not_principal (c : ℤ√(-5)) : idealTwo ≠ Ideal.span {c} := by
  intro h
  have hc : c ∈ idealTwo := h ▸ Ideal.mem_span_singleton_self c
  have h2 : c ∣ ⟨2, 0⟩ := Ideal.mem_span_singleton.mp (h ▸ Ideal.subset_span (by simp))
  have h3 : c ∣ ⟨1, 1⟩ := Ideal.mem_span_singleton.mp (h ▸ Ideal.subset_span (by simp))
  have n2 : c.norm ∣ 4 := by
    obtain ⟨d, hd⟩ := h2
    exact ⟨d.norm, by rw [← Zsqrtd.norm_mul, ← hd]; simp [Zsqrtd.norm]⟩
  have n3 : c.norm ∣ 6 := by
    obtain ⟨d, hd⟩ := h3
    exact ⟨d.norm, by rw [← Zsqrtd.norm_mul, ← hd]; simp [Zsqrtd.norm]⟩
  have n : c.norm ∣ 2 := by simpa using dvd_sub n3 n2
  have hle := Int.le_of_dvd (by norm_num) n
  obtain ⟨k, hk⟩ := idealTwo_parity hc
  obtain ⟨x, y⟩ := c
  simp only [Zsqrtd.norm] at n hle hk
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (y - 1), sq_nonneg (y + 1)]
  subst hy
  have hx1 : x ≤ 1 := by nlinarith
  have hx2 : -1 ≤ x := by nlinarith
  have hx : x = 0 := by omega
  subst hx
  simp at n

/-- **EX-001.** In `K₀(ℤ[√-5])` the class `[(2, 1 + √-5)] - [R]` is nonzero and twice it is
zero: it has order exactly 2. -/
theorem sqrtNegFive_torsion :
    addOrderOf (K0.cls (FGProj.ofInvertible idealTwo) - K0.cls (FGProj.regular (ℤ√(-5)))) = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine addOrderOf_eq_prime ?_ ?_
  · haveI : Module.Invertible (ℤ√(-5)) idealThree := .congr idealTwoEquivThree
    have hprin : (ℤ√(-5)) ≃ₗ[ℤ√(-5)] (idealTwo * idealThree : Ideal _) :=
      equivSpanSingleton one_sub_mem idealTwo_mul_idealThree
    have h : K0.cls (FGProj.ofInvertible idealTwo) + K0.cls (FGProj.ofInvertible idealThree) =
        K0.cls (FGProj.regular (ℤ√(-5))) + K0.cls (FGProj.regular (ℤ√(-5))) := by
      rw [← K0.cls_sum, ← K0.cls_sum]
      exact K0.cls_congr ((coprimeEquiv isCoprime_two_three).trans
        ((LinearEquiv.refl _ _).prodCongr hprin.symm))
    have h' : K0.cls (FGProj.ofInvertible idealThree) = K0.cls (FGProj.ofInvertible idealTwo) :=
      K0.cls_congr idealTwoEquivThree.symm
    rw [h'] at h
    rw [smul_sub, two_nsmul, two_nsmul, h, sub_self]
  · intro h
    have h1 : Pic.mk (ℤ√(-5)) idealTwo = 1 :=
      picCls_injective_one (by rw [picCls_mk]; exact sub_eq_zero.mp h)
    obtain ⟨e⟩ := Pic.mk_eq_one_iff.mp h1
    refine idealTwo_not_principal (e.symm 1 : idealTwo) (le_antisymm ?_ ?_)
    · intro x hx
      rw [Ideal.mem_span_singleton]
      refine ⟨e ⟨x, hx⟩, ?_⟩
      have := congrArg (Subtype.val) (e.symm.map_smul (e ⟨x, hx⟩) 1)
      rw [smul_eq_mul, mul_one, e.symm_apply_apply] at this
      rw [mul_comm]
      exact this
    · rw [Ideal.span_singleton_le_iff_mem]
      exact (e.symm 1).2

end SqrtNegFive

end KTheoryLab
