/-
K-Theory Research Lab — THM-023 (Rim): `K₀(ℤ[C_p]) ≅ K₀(ℤ[ζ_p]) ≅ ℤ ⊕ Cl(ℤ[ζ_p])`, `p` prime.

* `rimSquare`: the square `ℤ[X]/(Xᵖ-1) → ℤ[X]/(Φ_p)`, `X ↦ 1 : ℤ[X]/(Xᵖ-1) → ℤ`, over `𝔽_p`
  is a Milnor square;
* `exists_unit_lift`: the cyclotomic units `1 + ζ + ⋯ + ζ^(i-1)` map onto `𝔽_pˣ`;
* `K0.rim`: the map induced by `g ↦ ζ` (`rimπ_gen`) is an isomorphism (from `K0.milnorEquiv`);
* `K0.rimClassGroup`: with `ℤ[X]/(Φ_p) ≅ 𝓞(ℚ(ζ_p))` (Mathlib) and THM-010.
-/
import KTheoryLab.MilnorSquare
import KTheoryLab.Coordinates
import KTheoryLab.Dedekind
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

namespace KTheoryLab

open Polynomial

section Square

variable (p : ℕ) [hp : Fact p.Prime]

/-- `ℤ[ζ_p] = ℤ[X]/(Φ_p)`. -/
abbrev CycInt : Type := AdjoinRoot (cyclotomic p ℤ)

/-- `ℤ[X]/(Xᵖ-1) → ℤ[X]/(Φ_p)`. -/
noncomputable def rimπ₀ : AdjoinRoot (X ^ p - 1 : ℤ[X]) →+* CycInt p :=
  AdjoinRoot.lift (algebraMap ℤ _) (AdjoinRoot.root (cyclotomic p ℤ)) (by
    show eval₂ (AdjoinRoot.of _) _ _ = 0
    rw [← cyclotomic_prime_mul_X_sub_one ℤ p, eval₂_mul, AdjoinRoot.eval₂_root, zero_mul])

/-- The augmentation `X ↦ 1`. -/
noncomputable def rimε₀ : AdjoinRoot (X ^ p - 1 : ℤ[X]) →+* ℤ :=
  AdjoinRoot.lift (RingHom.id ℤ) 1 (by simp)

/-- `ζ ↦ 1`. -/
noncomputable def rimp : CycInt p →+* ZMod p :=
  AdjoinRoot.lift (Int.castRingHom (ZMod p)) 1 (by
    rw [← eval_map, map_cyclotomic_int, eval_one_cyclotomic_prime, CharP.cast_eq_zero])

theorem rimπ₀_mk (f : ℤ[X]) :
    rimπ₀ p (AdjoinRoot.mk _ f) = AdjoinRoot.mk (cyclotomic p ℤ) f := by
  rw [rimπ₀, AdjoinRoot.lift_mk]
  exact AdjoinRoot.aeval_eq f

theorem rimε₀_mk (f : ℤ[X]) : rimε₀ p (AdjoinRoot.mk _ f) = f.eval 1 := by
  rw [rimε₀, AdjoinRoot.lift_mk]
  exact (eval₂_id (p := f) (x := (1 : ℤ)))

theorem rimp_mk (f : ℤ[X]) : rimp p (AdjoinRoot.mk _ f) = (f.eval 1 : ℤ) := by
  rw [rimp, AdjoinRoot.lift_mk, ← Int.cast_one, ← eq_intCast (Int.castRingHom (ZMod p)) 1,
    eval₂_at_apply]
  rfl

theorem rimSquare₀ :
    IsMilnorSquare (rimπ₀ p) (rimε₀ p) (rimp p) (Int.castRingHom (ZMod p)) where
  comm r := by
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
    rw [rimπ₀_mk, rimε₀_mk, rimp_mk]
    rfl
  patch s z h := by
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective s
    rw [rimp_mk] at h
    obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp h
    refine ⟨AdjoinRoot.mk _ (f + cyclotomic p ℤ * C t), ?_, ?_⟩
    · rw [rimπ₀_mk, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    · rw [rimε₀_mk, eval_add, eval_mul, eval_C, eval_one_cyclotomic_prime]
      linarith
  inj r h1 h2 := by
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
    rw [rimπ₀_mk, AdjoinRoot.mk_eq_zero] at h1
    rw [rimε₀_mk] at h2
    obtain ⟨g, rfl⟩ := h1
    rw [eval_mul, eval_one_cyclotomic_prime, mul_eq_zero] at h2
    have hg : (X - C 1 : ℤ[X]) ∣ g :=
      dvd_iff_isRoot.mpr (h2.resolve_left (by exact_mod_cast hp.out.ne_zero))
    rw [AdjoinRoot.mk_eq_zero, ← cyclotomic_prime_mul_X_sub_one ℤ p]
    exact mul_dvd_mul_left _ (by simpa using hg)
  surj_p a := by
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨AdjoinRoot.mk _ (C z), by rw [rimp_mk, eval_C]⟩
  surj_q := ZMod.intCast_surjective

/-- `(1 + ⋯ + X^(a-1)) (1 + Xᵃ + ⋯ + X^(a(b-1))) = 1 + ⋯ + X^(ab-1)`. -/
theorem geom_sum_comp (a b : ℕ) : (∑ i ∈ Finset.range a, X ^ i : ℤ[X]) *
    ∑ i ∈ Finset.range b, (X ^ a) ^ i = ∑ i ∈ Finset.range (a * b), X ^ i := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (1 : ℤ))
  rw [C_1, ← mul_assoc, mul_geom_sum, mul_geom_sum, mul_geom_sum, pow_mul]

/-- Every unit of `𝔽_p` lifts to a (cyclotomic) unit of `ℤ[ζ_p]`. -/
theorem exists_unit_lift (a : (ZMod p)ˣ) : ∃ u : (CycInt p)ˣ, rimp p u = a := by
  let i := (a : ZMod p).val
  let j := ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val
  let U : ℤ[X] := ∑ l ∈ Finset.range i, X ^ l
  let W : ℤ[X] := ∑ l ∈ Finset.range j, (X ^ i) ^ l
  have hij : i * j % p = 1 := by
    have h : ((i * j : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.mul_inv, Nat.cast_one]
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ p).mp h
    rwa [Nat.mod_eq_of_lt hp.out.one_lt] at h'
  have hprod : AdjoinRoot.mk (cyclotomic p ℤ) (U * W) = 1 := by
    rw [geom_sum_comp, ← Nat.div_add_mod (i * j) p, hij, Finset.sum_range_succ, ← geom_sum_comp,
      ← cyclotomic_prime, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add, pow_mul,
      map_pow, map_pow, AdjoinRoot.mk_X]
    have hz : AdjoinRoot.root (cyclotomic p ℤ) ^ p = 1 := by
      have h := AdjoinRoot.mk_self (f := cyclotomic p ℤ)
      have h2 : AdjoinRoot.mk (cyclotomic p ℤ) (X ^ p - 1) = 0 := by
        rw [← cyclotomic_prime_mul_X_sub_one ℤ p, map_mul, h, zero_mul]
      rwa [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h2
    rw [hz, one_pow]
  refine ⟨Units.mkOfMulEqOne (AdjoinRoot.mk _ U) (AdjoinRoot.mk _ W) (by rw [← map_mul, hprod]), ?_⟩
  show rimp p (AdjoinRoot.mk _ U) = a
  rw [rimp_mk, eval_finsetSum]
  simp [i]

end Square

section Rim

variable (p : ℕ) [hp : Fact p.Prime]

/-- `K₀(ℤ) → K₀(𝔽_p)` is injective: both are generated by the regular module. -/
theorem K0.map_int_zmod_injective :
    Function.Injective (K0.map (Int.castRingHom (ZMod p))) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hgen : x = K0.equivIntPID ℤ x • K0.cls (FGProj.regular ℤ) := by
    apply (K0.equivIntPID ℤ).injective
    rw [map_zsmul, K0.equivIntPID_regular, smul_eq_mul, mul_one]
  rw [hgen, map_zsmul, K0.map_regular] at hx
  have h := congrArg (K0.equivInt (ZMod p)) hx
  rw [map_zsmul, K0.equivInt_regular, smul_eq_mul, mul_one, map_zero] at h
  exact (AddEquiv.map_eq_zero_iff _).mp h

/-- `π : ℤ[C_p] → ℤ[ζ_p]`, `g ↦ ζ`. -/
noncomputable def rimπ : CyclicAlgebra ℤ p →+* CycInt p :=
  (rimπ₀ p).comp (cyclicEquiv ℤ p).toRingEquiv.toRingHom

/-- `rimπ` sends the generator `g` to `ζ`. -/
theorem rimπ_gen : rimπ p (MonoidAlgebra.of ℤ _ (cycGen p)) =
    AdjoinRoot.root (cyclotomic p ℤ) := by
  show rimπ₀ p (cyclicEquiv ℤ p (MonoidAlgebra.of ℤ _ (cycGen p))) = _
  rw [cyclicEquiv_gen, ← AdjoinRoot.mk_X, rimπ₀_mk, AdjoinRoot.mk_X]

/-- The Milnor square of `ℤ[C_p]`. -/
theorem rimSquare : IsMilnorSquare (rimπ p)
    ((rimε₀ p).comp (cyclicEquiv ℤ p).toRingEquiv.toRingHom) (rimp p)
    (Int.castRingHom (ZMod p)) where
  comm r := (rimSquare₀ p).comm _
  patch s z h := by
    obtain ⟨r, h1, h2⟩ := (rimSquare₀ p).patch s z h
    refine ⟨(cyclicEquiv ℤ p).symm r, ?_, ?_⟩
    · show rimπ₀ p (cyclicEquiv ℤ p ((cyclicEquiv ℤ p).symm r)) = s
      rw [AlgEquiv.apply_symm_apply, h1]
    · show rimε₀ p (cyclicEquiv ℤ p ((cyclicEquiv ℤ p).symm r)) = z
      rw [AlgEquiv.apply_symm_apply, h2]
  inj r h1 h2 := (cyclicEquiv ℤ p).injective
    (((rimSquare₀ p).inj _ h1 h2).trans (map_zero (cyclicEquiv ℤ p)).symm)
  surj_p := (rimSquare₀ p).surj_p
  surj_q := (rimSquare₀ p).surj_q

/-- **THM-023 (Rim).** `g ↦ ζ` induces an isomorphism `K₀(ℤ[C_p]) ≅ K₀(ℤ[ζ_p])`. -/
theorem K0.map_rim_bijective : Function.Bijective (K0.map (rimπ p)) :=
  (K0.milnorEquiv (rimSquare p) (exists_unit_lift p) (K0.map_int_zmod_injective p)).bijective

/-- The isomorphism of Rim's theorem. -/
noncomputable def K0.rim : K0 (CyclicAlgebra ℤ p) ≃+ K0 (CycInt p) :=
  AddEquiv.ofBijective (K0.map (rimπ p)) (K0.map_rim_bijective p)

theorem K0.rim_apply (x : K0 (CyclicAlgebra ℤ p)) : K0.rim p x = K0.map (rimπ p) x := rfl

open NumberField

instance isCyclotomicExtension_rat : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
  have : NeZero ((p : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr hp.out.ne_zero⟩
  CyclotomicField.isCyclotomicExtension p ℚ

/-- The integral power basis `1, ζ, …, ζ^(p-2)` of `𝓞(ℚ(ζ_p))` (Mathlib). -/
noncomputable def cycBasis : PowerBasis ℤ (𝓞 (CyclotomicField p ℚ)) :=
  (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).integralPowerBasis

theorem cycBasis_minpoly : minpoly ℤ (cycBasis p).gen = cyclotomic p ℤ := by
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  rw [cycBasis, hζ.integralPowerBasis_gen, ← RingOfIntegers.minpoly_coe]
  exact (cyclotomic_eq_minpoly hζ hp.out.pos).symm

theorem cycBasis_aeval : aeval (cycBasis p).gen (cyclotomic p ℤ) = 0 := by
  rw [← cycBasis_minpoly, minpoly.aeval]

/-- `ℤ[X]/(Φ_p) ≅ 𝓞(ℚ(ζ_p))`. -/
noncomputable def cycIntEquiv : CycInt p ≃+* 𝓞 (CyclotomicField p ℚ) :=
  (AdjoinRoot.equiv' (cyclotomic p ℤ) (cycBasis p)
    (by rw [cycBasis_minpoly, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (cycBasis_aeval p)).toRingEquiv

/-- `cycIntEquiv` sends `ζ = X` to a primitive `p`-th root of unity of `𝓞(ℚ(ζ_p))`. -/
theorem cycIntEquiv_root :
    IsPrimitiveRoot (cycIntEquiv p (AdjoinRoot.root (cyclotomic p ℤ))) p := by
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  have h : cycIntEquiv p (AdjoinRoot.root (cyclotomic p ℤ)) = (cycBasis p).gen :=
    AdjoinRoot.lift_root (f := cyclotomic p ℤ) (cycBasis_aeval p)
  rw [h, cycBasis, hζ.integralPowerBasis_gen]
  exact hζ.toInteger_isPrimitiveRoot

/-- **THM-023 (Rim).** `K₀(ℤ[C_p]) ≅ ℤ ⊕ Cl(ℚ(ζ_p))`. -/
noncomputable def K0.rimClassGroup :
    K0 (CyclicAlgebra ℤ p) ≃+ ℤ × Additive (ClassGroup (𝓞 (CyclotomicField p ℚ))) :=
  (K0.rim p).trans ((K0.ringEquiv (cycIntEquiv p)).trans (K0.equivDedekind _))

/-- `[ℤ[C_p]] ↦ (1, 0)`, so `K₀(ℤ[C_p]) / ℤ[ℤ[C_p]] ≅ Cl(ℚ(ζ_p))`. -/
theorem K0.rimClassGroup_regular :
    K0.rimClassGroup p (K0.cls (FGProj.regular (CyclicAlgebra ℤ p))) = (1, 0) := by
  show K0.equivDedekind _ (K0.ringEquiv (cycIntEquiv p) (K0.map (rimπ p) (K0.cls _))) = _
  rw [K0.map_regular, K0.ringEquiv_regular, K0.equivDedekind_regular]

end Rim

end KTheoryLab
