/-
K-Theory Research Lab — THM-011b and THM-022: `K₀(F[Cₙ])` for a field `F` and any `n ≥ 1`.

* `cyclicEquiv k n : k[Cₙ] ≃ₐ[k] k[X]/(Xⁿ - 1)` for every commutative ring `k`;
* `K0.quotientPoly`: `K₀(F[X]/(g)) ≃+ ℤʳ`, with `r` the number of distinct monic irreducible
  factors of `g ≠ 0`;
* `K0.cyclicAlgebra`: the same for `F[Cₙ]` and `g = Xⁿ - 1`; regular class `(1,…,1)`, cone `ℕʳ`
  (coordinates: `Coordinates.lean`);
* `numFactors_modular`: in characteristic `p`, for `n = pᵃ m`, the polynomials `Xⁿ - 1` and
  `Xᵐ - 1` have the same number of distinct irreducible factors.
The description of `r` by cyclotomic cosets is not formalized.
-/
import KTheoryLab.Semisimple
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Radical.Basic

universe u

namespace KTheoryLab

open Algebra (GrothendieckAddGroup)
open Polynomial UniqueFactorizationMonoid

section Cyclic

variable (k : Type u) [CommRing k] (n : ℕ) [NeZero n]

/-- The group algebra of the cyclic group of order `n`. -/
abbrev CyclicAlgebra : Type u := MonoidAlgebra k (Multiplicative (ZMod n))

/-- The generator of `Cₙ`. -/
def cycGen : Multiplicative (ZMod n) := Multiplicative.ofAdd 1

theorem cycGen_pow_val (x : Multiplicative (ZMod n)) : cycGen n ^ (x.toAdd).val = x := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow]
  show (x.toAdd).val • (1 : ZMod n) = x.toAdd
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

theorem cycGen_pow_card : cycGen n ^ n = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow]
  show n • (1 : ZMod n) = 0
  simp

variable {n} in
/-- An element `a` with `aⁿ = 1` gives a homomorphism `Cₙ → A`. -/
def cycHom {A : Type u} [CommRing A] (a : A) (ha : a ^ n = 1) : Multiplicative (ZMod n) →* A where
  toFun x := a ^ (x.toAdd).val
  map_one' := by
    show a ^ (0 : ZMod n).val = 1
    rw [ZMod.val_zero, pow_zero]
  map_mul' x y := by
    show a ^ (x.toAdd + y.toAdd).val = _
    rw [← pow_add, ZMod.val_add]
    conv_rhs => rw [← Nat.div_add_mod ((x.toAdd).val + (y.toAdd).val) n, pow_add, pow_mul, ha,
      one_pow, one_mul]

theorem cycHom_gen {A : Type u} [CommRing A] (a : A) (ha : a ^ n = 1) :
    cycHom a ha (cycGen n) = a := by
  show a ^ (1 : ZMod n).val = a
  rcases Nat.lt_or_ge 1 n with h | h
  · haveI : Fact (1 < n) := ⟨h⟩
    rw [ZMod.val_one, pow_one]
  · have hn : n = 1 := le_antisymm h (NeZero.one_le)
    subst hn
    rw [pow_one] at ha
    rw [ha, one_pow]

theorem cyc_hom_ext {A : Type u} [CommRing A] {f g : Multiplicative (ZMod n) →* A}
    (h : f (cycGen n) = g (cycGen n)) : f = g := by
  refine MonoidHom.ext fun x => ?_
  rw [← cycGen_pow_val n x, map_pow, map_pow, h]

theorem root_pow_eq_one : (AdjoinRoot.root (X ^ n - 1 : k[X])) ^ n = 1 := by
  have h := AdjoinRoot.eval₂_root (X ^ n - 1 : k[X])
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, sub_eq_zero] at h
  exact h

/-- `k[Cₙ] ≅ k[X]/(Xⁿ - 1)`, the generator goes to `X`. -/
noncomputable def cyclicEquiv : CyclicAlgebra k n ≃ₐ[k] AdjoinRoot (X ^ n - 1 : k[X]) :=
  AlgEquiv.ofAlgHom
    (MonoidAlgebra.lift k _ _ (cycHom _ (root_pow_eq_one k n)))
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId k _) (MonoidAlgebra.of k _ (cycGen n)) (by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, ← map_pow, cycGen_pow_card, map_one, sub_self]))
    (AdjoinRoot.algHom_ext (by
      simp [cycHom_gen]))
    (MonoidAlgebra.algHom_ext' (cyc_hom_ext n (by
      simp [cycHom_gen])) (Subsingleton.elim _ _))

end Cyclic

section QuotientPoly

open scoped Classical

variable {F : Type u} [Field F]

/-- `F[X]/(qᵉ)` is local for `q` irreducible, `e ≥ 1`. -/
theorem isLocalRing_quotient_pow {P : Ideal F[X]} (hP : Prime P) {e : ℕ} (he : e ≠ 0) :
    IsLocalRing (F[X] ⧸ P ^ e) := by
  have hmax : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  have hne : P ^ e ≠ ⊤ := fun h => hmax.ne_top (top_le_iff.mp (h ▸ Ideal.pow_le_self he))
  haveI := Ideal.Quotient.nontrivial_iff.mpr hne
  refine IsLocalRing.of_unique_max_ideal ⟨P.map (Ideal.Quotient.mk (P ^ e)), ?_, ?_⟩
  · have := Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk (P ^ e))
      Ideal.Quotient.mk_surjective hmax
    refine this.resolve_left fun h => hmax.ne_top ?_
    have h2 := congrArg (Ideal.comap (Ideal.Quotient.mk (P ^ e))) h
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, Ideal.comap_top,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr (Ideal.pow_le_self he)] at h2
    exact h2
  · intro M hM
    have h1 : P ≤ M.comap (Ideal.Quotient.mk (P ^ e)) := by
      have hp : (M.comap (Ideal.Quotient.mk (P ^ e))).IsPrime := Ideal.comap_isPrime _ _
      refine hp.le_of_pow_le (n := e) ?_
      intro x hx
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact M.zero_mem
    have h2 := hmax.eq_of_le (Ideal.comap_ne_top _ hM.ne_top) h1
    exact (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective M).symm.trans
      (congrArg (Ideal.map (Ideal.Quotient.mk (P ^ e))) h2.symm)

/-- The number of distinct monic irreducible factors of `g`. -/
noncomputable def numFactors (g : F[X]) : ℕ := (primeFactors g).card

theorem prime_span_of_mem {g q : F[X]} (hq : q ∈ primeFactors g) : Prime (Ideal.span {q}) := by
  have h := prime_of_normalized_factor q (mem_primeFactors.mp hq)
  exact Ideal.prime_of_isPrime (by rw [Ne, Ideal.span_singleton_eq_bot]; exact h.ne_zero)
    ((Ideal.span_singleton_prime h.ne_zero).mpr h)

/-- The local factor of `F[X]/(g)` at `q`. -/
abbrev LocalFactor (g : F[X]) (q : primeFactors g) : Type u :=
  F[X] ⧸ (Ideal.span {(q : F[X])}) ^ (normalizedFactors g).count (q : F[X])

instance isLocalRing_localFactor (g : F[X]) (q : primeFactors g) : IsLocalRing (LocalFactor g q) :=
  isLocalRing_quotient_pow (prime_span_of_mem q.2)
    (Multiset.count_ne_zero.mpr (mem_primeFactors.mp q.2))

/-- Chinese remainder theorem: `F[X]/(g) ≅ ∏_q F[X]/(q^{e_q})`. -/
noncomputable def polyCRT {g : F[X]} (hg : g ≠ 0) :
    (F[X] ⧸ Ideal.span {g}) ≃+* ∀ q : primeFactors g, LocalFactor g q :=
  IsDedekindDomain.quotientEquivPiOfFinsetProdEq (Ideal.span {g}) (fun q => Ideal.span {q})
    (fun q => (normalizedFactors g).count q) (fun q hq => prime_span_of_mem hq)
    (fun q hq q' hq' hne h => hne (by
      have h1 := Ideal.span_singleton_eq_span_singleton.mp h
      exact h1.eq_of_normalized (normalize_normalized_factor q (mem_primeFactors.mp hq))
        (normalize_normalized_factor q' (mem_primeFactors.mp hq')))) (by
    simp_rw [Ideal.span_singleton_pow]
    rw [Ideal.prod_span_singleton]
    refine Ideal.span_singleton_eq_span_singleton.mpr ?_
    refine Associated.trans (Associated.of_eq ?_) (prod_normalizedFactors hg)
    rw [Finset.prod_multiset_count, toFinset_normalizedFactors])

/-- The same product indexed by `Fin r`. -/
noncomputable def polyCRTFin {g : F[X]} (hg : g ≠ 0) :
    (F[X] ⧸ Ideal.span {g}) ≃+*
      ∀ i : Fin (numFactors g), LocalFactor g ((primeFactors g).equivFin.symm i) :=
  (polyCRT hg).trans
    (RingEquiv.piCongrLeft' (fun q => LocalFactor g q) (primeFactors g).equivFin)

instance (g : F[X]) (i : Fin (numFactors g)) :
    IsLocalRing (LocalFactor g ((primeFactors g).equivFin.symm i)) :=
  isLocalRing_localFactor g _

/-- `K₀(F[X]/(g)) ≃+ ℤʳ`, `r` the number of distinct monic irreducible factors of `g ≠ 0`. -/
noncomputable def K0.quotientPoly {g : F[X]} (hg : g ≠ 0) :
    K0 (F[X] ⧸ Ideal.span {g}) ≃+ (Fin (numFactors g) → ℤ) :=
  K0.localProduct _ (polyCRTFin hg)

theorem X_pow_sub_one_ne_zero (n : ℕ) [NeZero n] : (X ^ n - 1 : F[X]) ≠ 0 := by
  simpa using X_pow_sub_C_ne_zero (R := F) (Nat.pos_of_ne_zero (NeZero.ne n)) 1

variable (F) (n : ℕ) [NeZero n]

/-- `F[Cₙ]` as a product of local rings. -/
noncomputable def cyclicLocalProduct :
    CyclicAlgebra F n ≃+* ∀ i : Fin (numFactors (X ^ n - 1 : F[X])),
      LocalFactor _ ((primeFactors (X ^ n - 1 : F[X])).equivFin.symm i) :=
  (cyclicEquiv F n).toRingEquiv.trans (polyCRTFin (X_pow_sub_one_ne_zero n))

/-- **THM-011b / THM-022.** `K₀(F[Cₙ]) ≃+ ℤʳ`, where `r` is the number of distinct monic
irreducible factors of `Xⁿ - 1` over the field `F`; any `n ≥ 1`, any characteristic. -/
noncomputable def K0.cyclicAlgebra :
    K0 (CyclicAlgebra F n) ≃+ (Fin (numFactors (X ^ n - 1 : F[X])) → ℤ) :=
  K0.localProduct _ (cyclicLocalProduct F n)

/-- `[F[Cₙ]] ↦ (1, …, 1)`. -/
theorem K0.cyclicAlgebra_regular :
    K0.cyclicAlgebra F n (K0.cls (FGProj.regular (CyclicAlgebra F n))) = 1 :=
  K0.localProduct_regular _ _

/-- The positive cone is `ℕʳ`. -/
theorem K0.cyclicAlgebra_cone :
    Set.range (fun v : V (CyclicAlgebra F n) =>
      K0.cyclicAlgebra F n (GrothendieckAddGroup.of v)) = {x | ∀ i, 0 ≤ x i} :=
  K0.localProduct_cone _ _

omit [NeZero n] in
/-- **Modular case.** In characteristic `p`, `X^(m pᵃ) - 1` and `Xᵐ - 1` have the same number
of distinct irreducible factors, so `K₀(F[C_{m pᵃ}])` and `K₀(F[Cₘ])` have the same rank. -/
theorem numFactors_modular (p : ℕ) [Fact p.Prime] [CharP F p] (a m : ℕ) :
    numFactors (X ^ (m * p ^ a) - 1 : F[X]) = numFactors (X ^ m - 1 : F[X]) := by
  have h : (X ^ (m * p ^ a) - 1 : F[X]) = (X ^ m - 1) ^ p ^ a := by
    rw [sub_pow_char_pow, one_pow, pow_mul]
  rw [numFactors, h, primeFactors_pow _ (pow_ne_zero a (Fact.out : p.Prime).ne_zero)]
  rfl

end QuotientPoly

end KTheoryLab
