/-
K-Theory Research Lab — THM-033, THM-034: units of finitely generated commutative rings, and the
finite generation of `K₁`.

* THM-033: if `R` is a reduced commutative ring, finitely generated over `ℤ`, then `Rˣ` is a
  finitely generated group (`units_fg_of_isReduced`; for domains this is a theorem of Roquette).
* THM-034: if `R` is commutative and finitely generated over `ℤ`, then `Rˣ` is finitely generated
  iff the additive group of the nilradical is, and `K₁(R)` is finitely generated iff `SK₁(R)` and
  the additive group of the nilradical are (`units_fg_iff_nilradical`, `K1.fg_iff_SK1_nilradical`).

The proof is by induction on the generators. The property `UnitsFG A` (every domain of finite type
and algebraic over `A` has finitely generated units) holds for the image of `ℤ` by Dirichlet's unit
theorem and passes from `A` to `A[X]`: finitely many valuations detect the units that are algebraic
over `A` (`exists_valuations`, `isAlgebraic_of_isIntegralElem`), and these embed in the units of a
domain algebraic over `A` (`exists_specialization`, `eq_one_of_isAlgebraic`). The proof on
paper is in `research/algebraic/THM-033-034-units.md`.
-/
import KTheoryLab.Nilpotent
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Valuation.LocalSubring

universe u

namespace KTheoryLab

open Polynomial IsDedekindDomain

noncomputable section

section Groups

theorem group_fg_iff_isNoetherian (G : Type*) [CommGroup G] :
    Group.FG G ↔ IsNoetherian ℤ (Additive G) :=
  GroupFG.iff_add_fg.trans (Module.Finite.iff_addGroup_fg.symm.trans
    ⟨fun _ => inferInstance, fun _ => inferInstance⟩)

/-- A subgroup of a finitely generated abelian group is finitely generated. -/
theorem group_fg_of_injective {G H : Type*} [CommGroup G] [CommGroup H] (f : G →* H)
    (hf : Function.Injective f) (hH : Group.FG H) : Group.FG G := by
  rw [group_fg_iff_isNoetherian] at hH ⊢
  exact isNoetherian_of_injective (MonoidHom.toAdditive f).toIntLinearMap hf

/-- If `f : G → H` has values in a finitely generated abelian group and `g : G → H'` is injective
on `ker f`, with `H'` finitely generated, then `G` is finitely generated. -/
theorem group_fg_of_ker {G H H' : Type*} [CommGroup G] [CommGroup H] [CommGroup H']
    (f : G →* H) (g : G →* H') (hH : Group.FG H) (hH' : Group.FG H')
    (h : ∀ x, f x = 1 → g x = 1 → x = 1) : Group.FG G := by
  have : Group.FG (H × H') := by
    rw [group_fg_iff_isNoetherian] at hH hH' ⊢
    exact isNoetherian_of_injective
      (AddMonoidHom.toIntLinearMap (MonoidHom.toAdditive (MonoidHom.fst H H')) |>.prod
        (AddMonoidHom.toIntLinearMap (MonoidHom.toAdditive (MonoidHom.snd H H'))))
      (fun a b hab => Prod.ext (congrArg Prod.fst hab) (congrArg Prod.snd hab))
  refine group_fg_of_injective (f.prod g) ?_ this
  rw [injective_iff_map_eq_one]
  exact fun x hx => h x (congrArg Prod.fst hx) (congrArg Prod.snd hx)

/-- An extension of finitely generated abelian groups is finitely generated. -/
theorem group_fg_of_ker_fg {G H : Type*} [CommGroup G] [CommGroup H] (f : G →* H)
    (hH : Group.FG H) (hk : Group.FG f.ker) : Group.FG G := by
  have hr : Group.FG f.range := group_fg_of_injective f.range.subtype Subtype.val_injective hH
  rw [GroupFG.iff_add_fg] at hr hk ⊢
  exact (addGroup_fg_iff_ker_range (MonoidHom.toAdditive f)).2 ⟨hk, hr⟩

theorem group_fg_pi {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, CommGroup (G i)]
    (h : ∀ i, Group.FG (G i)) : Group.FG (∀ i, G i) := by
  have := fun i => (group_fg_iff_isNoetherian (G i)).1 (h i)
  rw [group_fg_iff_isNoetherian]
  exact isNoetherian_of_injective (M := Additive (∀ i, G i)) (P := ∀ i, Additive (G i))
    (AddMonoidHom.toIntLinearMap
      { toFun := fun a i => Additive.ofMul (a.toMul i), map_zero' := rfl
        map_add' := fun _ _ => rfl })
    (fun _ _ h => h)

theorem group_fg_pi_int (ι : Type*) [Finite ι] : Group.FG (ι → Multiplicative ℤ) := by
  rw [group_fg_iff_isNoetherian]
  exact isNoetherian_of_injective (M := Additive (ι → Multiplicative ℤ)) (P := ι → ℤ)
    (AddMonoidHom.toIntLinearMap
      { toFun := fun a i => (a.toMul i).toAdd, map_zero' := rfl, map_add' := fun _ _ => rfl })
    (fun _ _ h => h)

end Groups

section Valuations

theorem finiteDimensional_of_essFiniteType (F K : Type*) [Field F] [Field K] [Algebra F K]
    [Algebra.EssFiniteType F K] [Algebra.IsAlgebraic F K] : FiniteDimensional F K := by
  obtain ⟨s, hs⟩ := IntermediateField.fg_top F K
  have h : FiniteDimensional F (IntermediateField.adjoin F (s : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral
  rw [hs] at h
  exact Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv

/-- **Finitely many valuations.** `D` is a Dedekind domain, `K` a finite extension of its field of
fractions, `g ≠ 0` in `D`. There are finitely many homomorphisms `Kˣ → ℤ` such that a `u` killed
by all of them and integral over `D[1/g]` is integral over `D`. -/
theorem exists_valuations (D K : Type*) [CommRing D] [IsDedekindDomain D] [Field K] [Algebra D K]
    [FaithfulSMul D K] [Algebra.EssFiniteType D K] [Algebra.IsAlgebraic D K] (g : D) (hg : g ≠ 0) :
    ∃ (r : ℕ) (f : Kˣ →* (Fin r → Multiplicative ℤ)), ∀ u : Kˣ, f u = 1 →
      (∃ N : ℕ, IsIntegral D (g ^ N • (u : K))) → IsIntegral D (u : K) := by
  let F := FractionRing D
  let : Algebra F K := FractionRing.liftAlgebra D K
  have : IsScalarTower D F K := FractionRing.isScalarTower_liftAlgebra (R := D) (K := K)
  have : Algebra.IsAlgebraic F K :=
    (IsFractionRing.comap_isAlgebraic_iff (A := D) (K := F)).1 inferInstance
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp D F K
  have : FiniteDimensional F K :=
    finiteDimensional_of_essFiniteType F K
  let L := separableClosure F K
  obtain ⟨p, hp⟩ := ExpChar.exists L
  let q := p ^ IsPurelyInseparable.exponent L K
  let φ : K →+* L := IsPurelyInseparable.iterateFrobenius L K p le_rfl
  have hφ : ∀ a, algebraMap L K (φ a) = a ^ q :=
    IsPurelyInseparable.algebraMap_iterateFrobenius L p le_rfl
  have hq : 0 < q := expChar_pow_pos L p _
  let C := integralClosure D L
  have : IsDedekindDomain C := integralClosure.isDedekindDomain D F L
  have : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension F L
  have : IsScalarTower D L K := .of_algebraMap_eq fun d => by
    rw [IsScalarTower.algebraMap_apply D F L, ← IsScalarTower.algebraMap_apply F L K,
      ← IsScalarTower.algebraMap_apply D F K]
  have : FaithfulSMul D L := FaithfulSMul.trans D F L
  have hgC : algebraMap D C g ≠ 0 := by
    intro h
    apply hg
    apply FaithfulSMul.algebraMap_injective D L
    rw [IsScalarTower.algebraMap_apply D C L, h, map_zero, map_zero]
  let T := {v : HeightOneSpectrum C | v.asIdeal ∣ Ideal.span {algebraMap D C g}}
  have hT : T.Finite := Ideal.finite_factors (by simpa using hgC)
  have : Finite T := hT
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  refine ⟨r, MonoidHom.pi fun i => ((e.symm i).1.valuationOfNeZero (K := L)).comp
    (Units.map φ.toMonoidHom), fun u hu ⟨N, hN⟩ => ?_⟩
  have h1 : ∀ v : HeightOneSpectrum C, v.valuation L (φ u) ≤ 1 := by
    intro v
    by_cases hv : v ∈ T
    · have h2 := congrFun hu (e ⟨v, hv⟩)
      have h3 := v.valuationOfNeZero_eq (K := L) (Units.map φ.toMonoidHom u)
      have h4 : v.valuationOfNeZero (K := L) (Units.map φ.toMonoidHom u) = 1 := by
        simpa using h2
      rw [h4] at h3
      exact h3.symm.le
    · have h2 : v.valuation L (algebraMap C L (algebraMap D C g)) = 1 := by
        rw [HeightOneSpectrum.valuation_eq_one_iff_notMem]
        intro h
        exact hv (Ideal.dvd_span_singleton.2 h)
      have h3 : IsIntegral D (φ (g ^ N • (u : K))) := by
        have : IsIntegral D (algebraMap L K (φ (g ^ N • (u : K)))) := by
          rw [hφ]
          exact hN.pow q
        exact isIntegral_algebraMap_iff.1 this
      have h4 := v.valuation_le_one (K := L) ⟨_, h3⟩
      have h5 : φ (algebraMap D K g) = algebraMap C L (algebraMap D C g) ^ q := by
        apply (algebraMap L K).injective
        rw [hφ, map_pow, ← IsScalarTower.algebraMap_apply D C L,
          ← IsScalarTower.algebraMap_apply D L K]
      change v.valuation L (φ (g ^ N • (u : K))) ≤ 1 at h4
      rwa [Algebra.smul_def, map_pow, map_mul, map_pow, h5, map_mul, map_pow, map_pow, h2, one_pow,
        one_pow, one_mul] at h4
  obtain ⟨c, hc⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L (φ u) h1
  have h2 : IsIntegral D ((u : K) ^ q) := by
    rw [← hφ, ← hc]
    exact isIntegral_algebraMap_iff.2 c.2
  exact IsIntegral.of_pow hq h2

end Valuations

section Places

theorem isIntegralElem_of_comp {R R' S : Type*} [CommRing R] [CommRing R'] [CommRing S]
    {f : R →+* S} (h : R →+* R') {f' : R' →+* S} (hc : f'.comp h = f) {s : S}
    (hs : f.IsIntegralElem s) : f'.IsIntegralElem s := by
  obtain ⟨p, hp, hp'⟩ := hs
  exact ⟨p.map h, hp.map h, by rwa [eval₂_map, hc]⟩

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- An element integral over `k[x]` and over `k[x⁻¹]` is algebraic over `k`: otherwise some
valuation ring of `K` contains `k` and not the element, but it contains `x` or `x⁻¹`. -/
theorem isAlgebraic_of_isIntegralElem (x : K) (u : K)
    (h1 : (aeval (R := k) x).toRingHom.IsIntegralElem u)
    (h2 : (aeval (R := k) x⁻¹).toRingHom.IsIntegralElem u) : IsAlgebraic k u := by
  by_contra hu
  have hu0 : u ≠ 0 := fun h => hu (h ▸ isAlgebraic_zero)
  let A : Subring K := (aeval (R := k) u⁻¹).toRingHom.range
  have hA : u⁻¹ ∈ A := ⟨X, aeval_X _⟩
  have hI : Ideal.span {(⟨u⁻¹, hA⟩ : A)} ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨⟨_, p, rfl⟩, hp⟩
    have hp' : u⁻¹ * aeval u⁻¹ p = 1 := (congrArg Subtype.val hp).symm
    have h3 : IsAlgebraic k u⁻¹ := by
      refine ⟨X * p - 1, fun h => ?_, by simp [hp']⟩
      simpa using congrArg (eval 0) h
    exact hu (inv_inv u ▸ h3.inv)
  obtain ⟨V, hV, hV'⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have huV : u ∉ V := by
    intro h
    have h3 : u⁻¹ ∈ V.nonunits := hV' ⟨_, Ideal.mem_span_singleton_self _, rfl⟩
    rw [ValuationSubring.mem_nonunits_iff, map_inv₀] at h3
    have h4 := (V.valuation_le_one_iff u).2 h
    have h5 : V.valuation u ≠ 0 := by simpa using hu0
    exact absurd h3 (not_lt.2 ((one_le_inv₀ (pos_iff_ne_zero.2 h5)).2 h4))
  have hk : ∀ a : k, algebraMap k K a ∈ V := fun a => hV ⟨C a, aeval_C _ a⟩
  have key : ∀ y ∈ V, (aeval (R := k) y).toRingHom.IsIntegralElem u → False := by
    intro y hy h
    apply huV
    have hr : ∀ p : k[X], aeval y p ∈ V := fun p => by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact V.add_mem _ _ hp hq
      | monomial n a =>
        rw [aeval_monomial]
        exact V.mul_mem _ _ (hk a) (pow_mem hy n)
    have h3 : (algebraMap V K).IsIntegralElem u :=
      isIntegralElem_of_comp ((aeval (R := k) y).toRingHom.codRestrict V hr) rfl h
    obtain ⟨v, hv⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := V) (K := K) h3
    rw [← hv]
    exact v.2
  rcases V.mem_or_inv_mem x with h | h
  · exact key _ h h1
  · exact key _ h h2

/-- An element integral over `k[x]` becomes integral over `k[x⁻¹]` after multiplication by a power
of `x⁻¹`. -/
theorem exists_pow_mul_isIntegralElem {x : K} (hx : x ≠ 0) {u : K}
    (h : (aeval (R := k) x).toRingHom.IsIntegralElem u) :
    ∃ N : ℕ, (aeval (R := k) x⁻¹).toRingHom.IsIntegralElem (x⁻¹ ^ N * u) := by
  let M := Localization.Away (X : k[X])
  let : Algebra k[X] K := (aeval (R := k) x⁻¹).toRingHom.toAlgebra
  have hX : algebraMap k[X] K X = x⁻¹ := aeval_X _
  have hunit : IsUnit (algebraMap k[X] K X) := by
    rw [hX]
    exact (inv_ne_zero hx).isUnit
  let : Algebra M K := (IsLocalization.Away.lift (S := M) X hunit).toAlgebra
  have : IsScalarTower k[X] M K :=
    .of_algebraMap_eq fun p => (IsLocalization.Away.lift_eq (S := M) X hunit p).symm
  have hinv : algebraMap M K (IsLocalization.Away.invSelf (X : k[X])) = x := by
    have h1 := congrArg (algebraMap M K) (IsLocalization.Away.mul_invSelf (S := M) (X : k[X]))
    rw [map_mul, map_one, ← IsScalarTower.algebraMap_apply, hX] at h1
    rw [inv_mul_eq_one₀ hx] at h1
    exact h1.symm
  have h2 : IsIntegral M u := by
    refine isIntegralElem_of_comp
      (eval₂RingHom ((algebraMap k[X] M).comp C) (IsLocalization.Away.invSelf (X : k[X]))) ?_ h
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
      rw [← IsScalarTower.algebraMap_apply]
      exact (aeval_C (R := k) x⁻¹ a).trans (aeval_C (R := k) x a).symm
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
      exact hinv.trans (aeval_X (R := k) x).symm
  obtain ⟨⟨m, N, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Submonoid.powers (X : k[X])) u h2
  refine ⟨N, ?_⟩
  have h3 : IsIntegral k[X] ((X : k[X]) ^ N • u) := hm
  rwa [Algebra.smul_def, map_pow, hX] at h3

/-- `exists_valuations` for `k[x] ⊆ K`, with `x` transcendental and `K` algebraic over `k(x)`. -/
theorem exists_valuations_polynomial [Algebra.EssFiniteType k K] {x : K} (hx : Transcendental k x)
    (hK : Algebra.IsAlgebraic (IntermediateField.adjoin k {x}) K) (g : k[X]) (hg : g ≠ 0) :
    ∃ (r : ℕ) (f : Kˣ →* (Fin r → Multiplicative ℤ)), ∀ u : Kˣ, f u = 1 →
      (∃ N : ℕ, (aeval (R := k) x).toRingHom.IsIntegralElem (aeval x g ^ N * (u : K))) →
        (aeval (R := k) x).toRingHom.IsIntegralElem (u : K) := by
  let : Algebra k[X] K := (aeval (R := k) x).toRingHom.toAlgebra
  have : IsScalarTower k k[X] K := .of_algebraMap_eq fun a => (aeval_C (R := k) x a).symm
  have : FaithfulSMul k[X] K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 hx)
  have : Algebra.EssFiniteType k[X] K := Algebra.EssFiniteType.of_comp k k[X] K
  have : Algebra.IsAlgebraic k[X] K := by
    have : Algebra.IsAlgebraic (Algebra.adjoin k {x}) K :=
      open scoped IntermediateField.algebraAdjoinAdjoin in
      (IsFractionRing.comap_isAlgebraic_iff (A := Algebra.adjoin k {x})
        (K := IntermediateField.adjoin k {x}) (C := K)).2 hK
    have halg : ∀ a : K, IsAlgebraic (Algebra.adjoin k {x}) a := Algebra.IsAlgebraic.isAlgebraic
    refine ⟨fun a => (halg a).of_ringHom_of_comp_eq
      ((aeval (R := k) x).toRingHom.codRestrict (Algebra.adjoin k {x}) fun p =>
        aeval_mem_adjoin_singleton k x) (RingHom.id K) ?_ Function.injective_id rfl⟩
    rintro ⟨y, hy⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨p, rfl⟩ := hy
    exact ⟨p, rfl⟩
  obtain ⟨r, f, hf⟩ := exists_valuations k[X] K g hg
  refine ⟨r, f, fun u hu ⟨N, hN⟩ => hf u hu ⟨N, ?_⟩⟩
  rw [Algebra.smul_def, map_pow]
  exact hN

end Places

section Induction

/-- A common denominator: a domain of finite type and algebraic over `D` is integral over
`D[1/g]` for some `g ≠ 0`. -/
theorem exists_common_denominator (D B : Type*) [CommRing D] [IsDomain D] [CommRing B]
    [Algebra D B] [Algebra.FiniteType D B] [Algebra.IsAlgebraic D B] :
    ∃ g : D, g ≠ 0 ∧ ∀ b : B, ∃ N : ℕ, IsIntegral D (g ^ N • b) := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra D B).FG)
  obtain ⟨g, hg, hgs⟩ := Algebra.IsAlgebraic.exists_integral_multiples D s
  refine ⟨g, hg, fun b => ?_⟩
  have hb : b ∈ Algebra.adjoin D (s : Set B) := hs ▸ Algebra.mem_top
  have hup : ∀ {N : ℕ} (M : ℕ) {b : B}, IsIntegral D (g ^ N • b) →
      IsIntegral D (g ^ (M + N) • b) := fun M b h => by
    rw [pow_add, mul_smul]
    exact h.smul _
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, by rw [pow_one]; exact hgs x hx⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_smul]; exact isIntegral_algebraMap⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    refine ⟨M + N, ?_⟩
    rw [smul_add]
    exact (add_comm N M ▸ hup N hM).add (hup M hN)
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    refine ⟨M + N, ?_⟩
    rw [pow_add, ← smul_mul_smul_comm]
    exact hM.mul hN

/-- A domain `B` of finite type over `A` maps to a field algebraic over `A` (Zariski's lemma). -/
theorem exists_algHom_field (A B : Type u) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [FaithfulSMul A B] [Algebra.FiniteType A B] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra A L) (_ : FaithfulSMul A L)
      (_ : Algebra.IsAlgebraic A L), Nonempty (B →ₐ[A] L) := by
  let k := FractionRing A
  let K := FractionRing B
  have : FaithfulSMul A K := FaithfulSMul.trans A B K
  let : Algebra k K := FractionRing.liftAlgebra A K
  have : IsScalarTower A k K := FractionRing.isScalarTower_liftAlgebra (R := A) (K := K)
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A B).FG)
  let S : Subalgebra k K := Algebra.adjoin k (algebraMap B K '' s)
  have : Algebra.FiniteType k S := by
    classical
    exact (Subalgebra.fg_iff_finiteType _).1 ⟨s.image (algebraMap B K), by rw [Finset.coe_image]⟩
  have hS : ∀ b : B, algebraMap B K b ∈ S := fun b => by
    have hb : b ∈ Algebra.adjoin A (s : Set B) := hs ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply A B K, IsScalarTower.algebraMap_apply A k K]
      exact S.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let : Field (S ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (S ⧸ m)
  have : FaithfulSMul k (S ⧸ m) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k (S ⧸ m)).injective
  have : FaithfulSMul A (S ⧸ m) := FaithfulSMul.trans A k (S ⧸ m)
  have : Algebra.IsAlgebraic A (S ⧸ m) := (IsFractionRing.comap_isAlgebraic_iff (K := k)).2
    inferInstance
  let φ : B →ₐ[A] (S ⧸ m) :=
    { toRingHom := (Ideal.Quotient.mk m).comp
        ((algebraMap B K).codRestrict S.toSubring hS)
      commutes' := fun a => by
        refine congrArg (Ideal.Quotient.mk m) (Subtype.ext ?_)
        change algebraMap B K (algebraMap A B a) = ((algebraMap A S a : S) : K)
        rw [← IsScalarTower.algebraMap_apply A B K]
        exact IsScalarTower.algebraMap_apply A S K a }
  exact ⟨S ⧸ m, inferInstance, inferInstance, inferInstance, inferInstance, ⟨φ⟩⟩

/-- A domain `B` of finite type over `A` maps to a domain of finite type and *algebraic* over
`A`. -/
theorem exists_specialization (A B : Type u) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [FaithfulSMul A B] [Algebra.FiniteType A B] :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsDomain C) (_ : Algebra A C) (_ : FaithfulSMul A C)
      (_ : Algebra.FiniteType A C) (_ : Algebra.IsAlgebraic A C), Nonempty (B →ₐ[A] C) := by
  obtain ⟨L, _, _, _, _, ⟨φ⟩⟩ := exists_algHom_field A B
  refine ⟨φ.range, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ⟨φ.rangeRestrict⟩⟩
  · exact (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h =>
      FaithfulSMul.algebraMap_injective A L (congrArg Subtype.val h)
  · exact Algebra.FiniteType.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  · exact ⟨fun c => (isAlgebraic_algebraMap_iff (A := L) (S := φ.range)
      Subtype.val_injective).1 (Algebra.IsAlgebraic.isAlgebraic (R := A) (c : L))⟩

/-- The second half of Lemma C: a homomorphism to a ring that contains `A` identifies no element
algebraic over `A` with `1`, except `1`. -/
theorem eq_one_of_isAlgebraic {A B C : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [CommRing C] [Algebra A B] [Algebra A C] [FaithfulSMul A C] (φ : B →ₐ[A] C) {b : B}
    (hb : IsAlgebraic A b) (h : φ b = 1) : b = 1 := by
  by_contra h1
  have h0 : b - 1 ≠ 0 := sub_ne_zero.2 h1
  obtain ⟨a, ha, c, hc⟩ :=
    (hb.sub isAlgebraic_one).exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero h0)
  apply ha
  apply FaithfulSMul.algebraMap_injective A C
  rw [map_zero, ← φ.commutes, hc, map_mul, map_sub, h, map_one, sub_self, zero_mul]

/-- Every domain that contains `A` and is of finite type and algebraic over `A` has a finitely
generated group of units. -/
def UnitsFG (A : Type u) [CommRing A] : Prop :=
  ∀ (B : Type u) [CommRing B] [IsDomain B] [Algebra A B] [FaithfulSMul A B]
    [Algebra.FiniteType A B] [Algebra.IsAlgebraic A B], Group.FG Bˣ

/-- **Inductive step**: adding a variable. -/
theorem UnitsFG.polynomial {A : Type u} [CommRing A] [IsDomain A] (hA : UnitsFG A) :
    UnitsFG A[X] := by
  intro B _ _ _ _ _ _
  let : Algebra A B := ((algebraMap A[X] B).comp C).toAlgebra
  have : IsScalarTower A A[X] B := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul A B := FaithfulSMul.trans A A[X] B
  have : Algebra.FiniteType A B := Algebra.FiniteType.trans (S := A[X]) inferInstance inferInstance
  let k := FractionRing A
  let K := FractionRing B
  have : FaithfulSMul A K := FaithfulSMul.trans A B K
  let : Algebra k K := FractionRing.liftAlgebra A K
  have : IsScalarTower A k K := FractionRing.isScalarTower_liftAlgebra (R := A) (K := K)
  have : Algebra.EssFiniteType A K := Algebra.EssFiniteType.comp A B K
  have : Algebra.EssFiniteType k K := Algebra.EssFiniteType.of_comp A k K
  let x : K := algebraMap B K (algebraMap A[X] B X)
  -- the two descriptions of `A[X] → K`
  have hcomp : (aeval (R := k) x).toRingHom.comp (mapRingHom (algebraMap A k)) =
      algebraMap A[X] K := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · change aeval x (Polynomial.map (algebraMap A k) (C a)) = _
      rw [map_C, aeval_C, ← IsScalarTower.algebraMap_apply A k K,
        IsScalarTower.algebraMap_apply A[X] B K, IsScalarTower.algebraMap_apply A B K]
      rfl
    · change aeval x (Polynomial.map (algebraMap A k) X) = _
      rw [map_X, aeval_X, IsScalarTower.algebraMap_apply A[X] B K]
  have hinjK : Function.Injective (algebraMap A[X] K) :=
    have := FaithfulSMul.trans A[X] B K
    FaithfulSMul.algebraMap_injective A[X] K
  have hx : Transcendental k x := by
    intro h
    have h1 : IsAlgebraic A x := (IsFractionRing.isAlgebraic_iff A k K).2 h
    obtain ⟨p, hp, hp'⟩ := h1
    apply hp
    apply hinjK
    rw [map_zero, ← hp', ← hcomp]
    change aeval x (Polynomial.map (algebraMap A k) p) = _
    rw [aeval_map_algebraMap]
  have hx0 : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)
  have hxi : Transcendental k x⁻¹ := fun h => hx (inv_inv x ▸ h.inv)
  have hK : Algebra.IsAlgebraic (IntermediateField.adjoin k {x}) K := by
    have : Algebra.IsAlgebraic A[X] K := 
      have : Algebra.IsAlgebraic B K := IsLocalization.isAlgebraic K (nonZeroDivisors B)
      Algebra.IsAlgebraic.trans A[X] B K
    let ψ : A[X] →+* IntermediateField.adjoin k {x} :=
      (algebraMap A[X] K).codRestrict _ fun p => by
        rw [← hcomp]
        exact IntermediateField.algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton k x)
    have hψ : Function.Injective ψ := fun a b h => hinjK (congrArg Subtype.val h)
    refine ⟨fun a => ?_⟩
    have := (Algebra.IsAlgebraic.isAlgebraic (R := A[X]) a).ringHom_of_comp_eq ψ (RingHom.id K) hψ
      rfl
    exact this
  have hKi : Algebra.IsAlgebraic (IntermediateField.adjoin k {x⁻¹}) K := by
    have : IntermediateField.adjoin k {x⁻¹} = IntermediateField.adjoin k {x} := by
      apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
      · exact inv_mem (IntermediateField.mem_adjoin_simple_self k x)
      · simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k x⁻¹)
    rw [this]
    exact hK
  obtain ⟨g, hg, hgB⟩ := exists_common_denominator A[X] B
  have hg' : g.map (algebraMap A k) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff (IsFractionRing.injective A k)]
  obtain ⟨r₁, f₁, hf₁⟩ := exists_valuations_polynomial hx hK _ hg'
  obtain ⟨r₂, f₂, hf₂⟩ := exists_valuations_polynomial hxi hKi X X_ne_zero
  obtain ⟨C, _, _, _, _, _, _, ⟨φ⟩⟩ := exists_specialization A B
  let j : Bˣ →* Kˣ := Units.map (algebraMap B K).toMonoidHom
  refine group_fg_of_ker ((f₁.comp j).prod (f₂.comp j)) (Units.map φ.toRingHom.toMonoidHom)
    ?_ (hA C) fun u hu hu' => ?_
  · refine group_fg_of_ker (MonoidHom.fst _ _) (MonoidHom.snd _ _) (group_fg_pi_int (Fin r₁))
      (group_fg_pi_int (Fin r₂)) fun a h1 h2 => Prod.ext h1 h2
  · have h1 : (aeval (R := k) x).toRingHom.IsIntegralElem (algebraMap B K u) := by
      refine hf₁ (j u) (congrArg Prod.fst hu) ?_
      obtain ⟨N, hN⟩ := hgB u
      refine ⟨N, isIntegralElem_of_comp (mapRingHom (algebraMap A k)) hcomp ?_⟩
      have h2 : IsIntegral A[X] (algebraMap B K (g ^ N • (u : B))) :=
        hN.map (IsScalarTower.toAlgHom A[X] B K)
      rw [Algebra.smul_def, map_mul, map_pow, map_pow, ← IsScalarTower.algebraMap_apply A[X] B K,
        ← hcomp] at h2
      exact h2
    have h2 : (aeval (R := k) x⁻¹).toRingHom.IsIntegralElem (algebraMap B K u) := by
      refine hf₂ (j u) (congrArg Prod.snd hu) ?_
      rw [aeval_X]
      exact exists_pow_mul_isIntegralElem hx0 h1
    have h3 : IsAlgebraic A (u : B) := by
      have := (IsFractionRing.isAlgebraic_iff A k K).2 (isAlgebraic_of_isIntegralElem x _ h1 h2)
      exact (isAlgebraic_algebraMap_iff (IsFractionRing.injective B K)).1 this
    exact Units.ext (eq_one_of_isAlgebraic φ h3 (congrArg Units.val hu'))

theorem isAlgebraic_adjoin_singleton {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [Algebra A B] {y : B} (hy : IsAlgebraic A y) :
    Algebra.IsAlgebraic A (Algebra.adjoin A {y}) := by
  refine ⟨fun ⟨z, hz⟩ => Subalgebra.isAlgebraic_iff_isAlgebraic_val.2 ?_⟩
  change IsAlgebraic A z
  induction hz using Algebra.adjoin_induction with
  | mem z hz => exact (Set.mem_singleton_iff.1 hz) ▸ hy
  | algebraMap a => exact isAlgebraic_algebraMap a
  | add _ _ _ _ h h' => exact h.add h'
  | mul _ _ _ _ h h' => exact h.mul h'

/-- Adjoining finitely many elements. -/
theorem UnitsFG.of_generators (n : ℕ) : ∀ (A : Type u) [CommRing A] [IsDomain A], UnitsFG A →
    ∀ (B : Type u) [CommRing B] [IsDomain B] [Algebra A B] [FaithfulSMul A B] (y : Fin n → B),
      Algebra.adjoin A (Set.range y) = ⊤ → Group.FG Bˣ := by
  induction n with
  | zero =>
    intro A _ _ hA B _ _ _ _ y hy
    have hs : Function.Surjective (algebraMap A B) := by
      rw [Set.range_eq_empty, Algebra.adjoin_empty] at hy
      exact fun b => Algebra.mem_bot.1 (hy ▸ Algebra.mem_top)
    have : Algebra.FiniteType A B := Algebra.FiniteType.of_surjective (Algebra.ofId A B) hs
    have : Algebra.IsAlgebraic A B := ⟨fun b => by
      obtain ⟨a, rfl⟩ := hs b
      exact isAlgebraic_algebraMap a⟩
    exact hA B
  | succ n ih =>
    intro A _ _ hA B _ _ _ _ y hy
    -- it is enough to find `A'` over which the last `n` elements generate
    have key : ∀ (A' : Type u) [CommRing A'] [IsDomain A'] [Algebra A' B] [FaithfulSMul A' B],
        UnitsFG A' → (∀ a : A, algebraMap A B a ∈ (algebraMap A' B).range) →
          y 0 ∈ (algebraMap A' B).range → Group.FG Bˣ := by
      intro A' _ _ _ _ hA' h1 h2
      refine ih A' hA' B (fun i => y i.succ) (eq_top_iff.2 fun b _ => ?_)
      have hb : b ∈ Algebra.adjoin A (Set.range y) := hy ▸ Algebra.mem_top
      induction hb using Algebra.adjoin_induction with
      | mem b hb =>
        obtain ⟨i, rfl⟩ := hb
        refine Fin.cases ?_ (fun i => Algebra.subset_adjoin ⟨i, rfl⟩) i
        obtain ⟨a, ha⟩ := h2
        exact ha ▸ Subalgebra.algebraMap_mem _ a
      | algebraMap a =>
        obtain ⟨a', ha⟩ := h1 a
        exact ha ▸ Subalgebra.algebraMap_mem _ a'
      | add _ _ _ _ h h' => exact add_mem (h trivial) (h' trivial)
      | mul _ _ _ _ h h' => exact mul_mem (h trivial) (h' trivial)
    by_cases ht : IsAlgebraic A (y 0)
    · let A' := Algebra.adjoin A {y 0}
      refine key A' ?_ (fun a => ⟨algebraMap A A' a, rfl⟩)
        ⟨⟨y 0, Algebra.self_mem_adjoin_singleton A _⟩, rfl⟩
      intro E _ _ _ _ _ _
      let : Algebra A E := ((algebraMap A' E).comp (algebraMap A A')).toAlgebra
      have : IsScalarTower A A' E := .of_algebraMap_eq fun _ => rfl
      have : FaithfulSMul A E := FaithfulSMul.trans A A' E
      have : Algebra.FiniteType A A' :=
        (Subalgebra.fg_iff_finiteType _).1 ⟨{y 0}, by rw [Finset.coe_singleton]⟩
      have : Algebra.FiniteType A E :=
        Algebra.FiniteType.trans (S := A') inferInstance inferInstance
      have : Algebra.IsAlgebraic A A' :=
        isAlgebraic_adjoin_singleton ht
      have : Algebra.IsAlgebraic A E := Algebra.IsAlgebraic.trans A A' E
      exact hA E
    · let : Algebra A[X] B := (aeval (R := A) (y 0)).toRingHom.toAlgebra
      have : FaithfulSMul A[X] B :=
        (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 ht)
      exact key A[X] hA.polynomial (fun a => ⟨C a, aeval_C _ a⟩) ⟨X, aeval_X _⟩

end Induction

section Main

/-- The case of characteristic zero and dimension one, from Dirichlet's unit theorem. -/
theorem units_fg_of_charZero (B K : Type*) [CommRing B] [IsDomain B] [CharZero B] [Field K]
    [Algebra B K] [IsFractionRing B K] [Algebra.FiniteType ℤ B] [Algebra.IsAlgebraic ℤ B] :
    Group.FG Bˣ := by
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective B K)
  have : Algebra.IsAlgebraic B K := IsLocalization.isAlgebraic K (nonZeroDivisors B)
  have : Algebra.IsAlgebraic ℤ K := Algebra.IsAlgebraic.trans ℤ B K
  have : Algebra.EssFiniteType B K := .of_isLocalization _ (nonZeroDivisors B)
  have : Algebra.EssFiniteType ℤ K := Algebra.EssFiniteType.comp ℤ B K
  have : Algebra.EssFiniteType ℚ K := Algebra.EssFiniteType.of_comp ℤ ℚ K
  have : Algebra.IsAlgebraic ℚ K :=
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ)).1 inferInstance
  have : FiniteDimensional ℚ K := finiteDimensional_of_essFiniteType ℚ K
  have : NumberField K := ⟨⟩
  obtain ⟨g, hg, hgB⟩ := exists_common_denominator ℤ B
  obtain ⟨r, f, hf⟩ := exists_valuations ℤ K g hg
  let j : Bˣ →* Kˣ := Units.map (algebraMap B K).toMonoidHom
  have hj : Function.Injective j := Units.map_injective (IsFractionRing.injective B K)
  have hint : ∀ u : Bˣ, f (j u) = 1 → IsIntegral ℤ (j u : K) := fun u hu => by
    obtain ⟨N, hN⟩ := hgB u
    refine hf (j u) hu ⟨N, ?_⟩
    have := hN.map (IsScalarTower.toAlgHom ℤ B K)
    rwa [map_smul] at this
  let e : (NumberField.RingOfIntegers K)ˣ →* Kˣ :=
    Units.map (algebraMap (NumberField.RingOfIntegers K) K).toMonoidHom
  have : Group.FG (NumberField.RingOfIntegers K)ˣ := Group.fg_iff_monoid_fg.2 inferInstance
  have he : Group.FG e.range := Group.fg_of_surjective e.rangeRestrict_surjective
  have hker : Group.FG (f.comp j).ker := by
    refine group_fg_of_injective ((j.comp (f.comp j).ker.subtype).codRestrict e.range ?_) ?_ he
    · intro u
      have h1 := hint u.1 u.2
      have h2 := hint u.1⁻¹ (by
        have : f (j u.1) = 1 := u.2
        rw [map_inv, map_inv, this, inv_one])
      have h3 : (j u.1 : K) * (j u.1⁻¹ : K) = 1 := by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      exact ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext h3, Subtype.ext ((mul_comm _ _).trans h3)⟩,
        Units.ext rfl⟩
    · exact fun u v h => Subtype.ext (hj (congrArg Subtype.val h))
  exact group_fg_of_ker_fg (f.comp j) (group_fg_pi_int (Fin r)) hker

/-- The base of the induction: the image of `ℤ`, that is `ℤ` or `𝔽_p`. The first case is
Dirichlet's unit theorem. -/
theorem unitsFG_of_int_surjective {A : Type u} [CommRing A] [IsDomain A]
    (hs : Function.Surjective (Int.castRingHom A)) : UnitsFG A := by
  intro B _ _ _ _ _ _
  by_cases h0 : CharZero B
  · have : Algebra.FiniteType ℤ A :=
      Algebra.FiniteType.of_surjective (Algebra.ofId ℤ A) hs
    have : Algebra.FiniteType ℤ B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
    have : Algebra.IsAlgebraic ℤ B := ⟨fun b =>
      (Algebra.IsAlgebraic.isAlgebraic (R := A) b).of_ringHom_of_comp_eq (Int.castRingHom A)
        (RingHom.id B) hs Function.injective_id (RingHom.ext_int _ _)⟩
    exact units_fg_of_charZero B (FractionRing B)
  · have h1 : ∃ n : ℤ, n ≠ 0 ∧ (n : A) = 0 := by
      by_contra h
      push Not at h
      apply h0
      refine charZero_of_inj_zero fun n hn => ?_
      by_contra hn0
      refine h n (by exact_mod_cast hn0) (FaithfulSMul.algebraMap_injective A B ?_)
      rw [map_zero, map_intCast]
      exact_mod_cast hn
    obtain ⟨n, hn, hnA⟩ := h1
    have : Finite A := by
      have : Finite (ℤ ⧸ Ideal.span {n}) := by
        have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.2 hn⟩
        exact Finite.of_equiv _ (Int.quotientSpanEquivZMod n).symm.toEquiv
      refine Finite.of_surjective (Ideal.Quotient.lift (Ideal.span {n}) (Int.castRingHom A)
        fun a ha => ?_) (Ideal.Quotient.lift_surjective_of_surjective _ _ hs)
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
      rw [map_mul, eq_intCast, hnA, zero_mul]
    let : Field A := (Finite.isField_of_domain A).toField
    have : Algebra.IsIntegral A B := Algebra.IsAlgebraic.isIntegral
    have : Module.Finite A B := Algebra.IsIntegral.finite
    have : Finite B := Module.finite_of_finite A
    infer_instance

/-- **Units of a finitely generated domain** (Roquette). -/
theorem units_fg_of_isDomain (B : Type u) [CommRing B] [IsDomain B] [Algebra.FiniteType ℤ B] :
    Group.FG Bˣ := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ B).FG)
  let A := (Int.castRingHom B).range
  have hA : UnitsFG A := unitsFG_of_int_surjective fun ⟨_, n, h⟩ => ⟨n, Subtype.ext
    ((map_intCast A.subtype n).trans h)⟩
  refine hA.of_generators s.card A B (fun i => (s.equivFin.symm i : B)) (eq_top_iff.2 fun b _ => ?_)
  have hb : b ∈ Algebra.adjoin ℤ (s : Set B) := hs ▸ Algebra.mem_top
  induction hb using Algebra.adjoin_induction with
  | mem b hb => exact Algebra.subset_adjoin ⟨s.equivFin ⟨b, hb⟩, by simp⟩
  | algebraMap n => exact Subalgebra.algebraMap_mem _ (⟨n, n, rfl⟩ : A)
  | add _ _ _ _ h h' => exact add_mem (h trivial) (h' trivial)
  | mul _ _ _ _ h h' => exact mul_mem (h trivial) (h' trivial)

theorem finiteType_int_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] (f : R →+* S) (hf : Function.Surjective f) : Algebra.FiniteType ℤ S :=
  Algebra.FiniteType.of_surjective f.toIntAlgHom hf

/-- **THM-033.** The units of a reduced commutative ring finitely generated over `ℤ` form a
finitely generated group. -/
theorem units_fg_of_isReduced (R : Type u) [CommRing R] [IsReduced R] [Algebra.FiniteType ℤ R] :
    Group.FG Rˣ := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  have : Finite (minimalPrimes R) := minimalPrimes.finite_of_isNoetherianRing R
  have hp : ∀ p : minimalPrimes R, p.1.IsPrime := fun p => p.2.1.1
  let f : Rˣ →* ∀ p : minimalPrimes R, (R ⧸ p.1)ˣ :=
    MonoidHom.pi fun p => Units.map (Ideal.Quotient.mk p.1).toMonoidHom
  refine group_fg_of_injective f ?_ (group_fg_pi fun p => ?_)
  · rw [injective_iff_map_eq_one]
    intro u hu
    have h1 : (u : R) - 1 ∈ sInf (minimalPrimes R) := by
      refine Ideal.mem_sInf.2 fun {p} hp => ?_
      exact Ideal.Quotient.eq.1 (congrArg Units.val (congrFun hu ⟨p, hp⟩))
    have h2 : sInf (minimalPrimes R) = (⊥ : Ideal R) := by
      rw [minimalPrimes, Ideal.sInf_minimalPrimes]
      exact nilradical_eq_zero R
    rw [h2, Ideal.mem_bot, sub_eq_zero] at h1
    exact Units.ext h1
  · have := hp p
    have := finiteType_int_of_surjective (Ideal.Quotient.mk p.1) Ideal.Quotient.mk_surjective
    exact units_fg_of_isDomain (R ⧸ p.1)

/-- **THM-034, units.** For `R` commutative and finitely generated over `ℤ`, the group `Rˣ` is
finitely generated iff the additive group of the nilradical is. -/
theorem units_fg_iff_nilradical (R : Type u) [CommRing R] [Algebra.FiniteType ℤ R] :
    Group.FG Rˣ ↔ AddGroup.FG (nilradical R) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  rw [← principalUnits_fg_iff (IsNoetherianRing.isNilpotent_nilradical R)]
  have : IsReduced (R ⧸ nilradical R) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  have := finiteType_int_of_surjective (Ideal.Quotient.mk (nilradical R))
    Ideal.Quotient.mk_surjective
  exact ⟨fun h => group_fg_of_injective (principalUnits (nilradical R)).subtype
    Subtype.val_injective h, fun h => group_fg_of_ker_fg
      (Units.map (Ideal.Quotient.mk (nilradical R)).toMonoidHom) (units_fg_of_isReduced _) h⟩

/-- **THM-034.** For `R` commutative and finitely generated over `ℤ`, `K₁(R)` is finitely generated
iff `SK₁(R) = ker det` and the additive group of the nilradical are. -/
theorem K1.fg_iff_SK1_nilradical (R : Type u) [CommRing R] [Algebra.FiniteType ℤ R] :
    Group.FG (K1 R) ↔ Group.FG (K1.det R).ker ∧ AddGroup.FG (nilradical R) := by
  rw [← units_fg_iff_nilradical]
  refine ⟨fun h => ⟨group_fg_of_injective (K1.det R).ker.subtype Subtype.val_injective h, ?_⟩,
    fun h => group_fg_of_ker_fg _ h.2 h.1⟩
  exact Group.fg_of_surjective (f := K1.det R) fun u => ⟨K1.ofUnits R u, K1.det_ofUnits u⟩

end Main

end

end KTheoryLab
