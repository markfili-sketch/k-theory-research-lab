/-
K-Theory Research Lab — THM-010: `K₀(R) ≅ ℤ ⊕ Cl(R)` for a Dedekind domain `R`.

The isomorphism is built from right to left: `(n, [I]) ↦ n[R] + ([I] - [R])`.
* Homomorphism: `I ⊕ J ≅ R ⊕ IJ` (LEM-002), by Mathlib's moving lemma
  `ClassGroup.exists_mk0_eq_and_isCoprime` and the comaximal case (`coprimeEquiv`, valid in
  every commutative ring).
* Surjective: Steinitz decomposition (LEM-005), by splitting off the image of a linear form.
* Injective: rank over the fraction field, and "an invertible stably free module is free"
  (Mathlib: `Module.free_of_isStablyFree_of_invertible`), which replaces the determinant ideal
  LEM-010 of the paper proof.

Mathlib's `IsDedekindDomain` includes fields (then `Cl` is trivial).
-/
import KTheoryLab.BaseChange
import KTheoryLab.Split
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.StdBasis

universe u

namespace KTheoryLab

open Algebra (GrothendieckAddGroup)
open CommRing (Pic)
open scoped nonZeroDivisors TensorProduct

section Coprime

variable {R : Type u} [CommRing R] {I J : Ideal R}

/-- The sum map `I ⊕ J → R`. -/
def sumMap (I J : Ideal R) : (I × J) →ₗ[R] R := I.subtype.coprod J.subtype

/-- For comaximal ideals, `ker (I ⊕ J → R) ≅ IJ`, `(a, -a) ↦ a`. -/
def kerSumEquiv (h : IsCoprime I J) : LinearMap.ker (sumMap I J) ≃ₗ[R] (I * J : Ideal R) where
  toFun x := ⟨(x : I × J).1, by
    rw [Ideal.mul_eq_inf_of_isCoprime h]
    refine ⟨(x : I × J).1.2, ?_⟩
    have hx : ((x : I × J).1 : R) + ((x : I × J).2 : R) = 0 := x.2
    rw [eq_neg_of_add_eq_zero_left hx]
    exact J.neg_mem (x : I × J).2.2⟩
  invFun y := ⟨(⟨(y : R), Ideal.mul_le_left (I := I) (J := J) y.2⟩,
      ⟨-(y : R), J.neg_mem (Ideal.mul_le_right (I := I) (J := J) y.2)⟩), by
    show (y : R) + -(y : R) = 0
    exact add_neg_cancel _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    have hx : ((x : I × J).1 : R) + ((x : I × J).2 : R) = 0 := x.2
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    show -((x : I × J).1 : R) = ((x : I × J).2 : R)
    exact neg_eq_of_add_eq_zero_right hx
  right_inv _ := rfl

/-- **LEM-002, comaximal case**, in any commutative ring: `I ⊕ J ≅ R ⊕ IJ` if `I + J = R`. -/
noncomputable def coprimeEquiv (h : IsCoprime I J) : (I × J) ≃ₗ[R] R × (I * J : Ideal R) :=
  have hx := Ideal.isCoprime_iff_exists.mp h
  let x := hx.choose
  let y := hx.choose_spec.2.choose
  have hxI : x ∈ I := hx.choose_spec.1
  have hyJ : y ∈ J := hx.choose_spec.2.choose_spec.1
  have hxy : x + y = 1 := hx.choose_spec.2.choose_spec.2
  (splitOff (sumMap I J) (LinearMap.toSpanSingleton R (I × J) (⟨x, hxI⟩, ⟨y, hyJ⟩)) (fun r => by
    show r * x + r * y = r
    rw [← mul_add, hxy, mul_one])).trans
    ((LinearEquiv.refl R R).prodCongr (kerSumEquiv h))

end Coprime

section Invertible

variable {R : Type u} [CommRing R]

/-- An invertible module as a bundled f.g. projective module. -/
def FGProj.ofInvertible (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L] :
    FGProj R := ⟨L, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The class in `K₀(R)` of an element of the Picard group. -/
noncomputable def picCls (L : Pic R) : K0 R := K0.cls (FGProj.ofInvertible L)

theorem picCls_mk (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L] :
    picCls (Pic.mk R L) = K0.cls (FGProj.ofInvertible L) :=
  K0.cls_congr (Pic.mk.linearEquiv R L)

theorem picCls_one : picCls (1 : Pic R) = K0.cls (FGProj.regular R) := by
  rw [← Pic.mk_self, picCls_mk]
  rfl

/-- `[L] = [R]` in `K₀(R)` only if `L ≅ R`. -/
theorem picCls_injective_one {L : Pic R} (h : picCls L = K0.cls (FGProj.regular R)) : L = 1 := by
  obtain ⟨n, ⟨e⟩⟩ := K0.stable_of_cls_eq h
  let e' : (L × (Fin n → R)) ≃ₗ[R] R × (Fin n → R) := e
  haveI : Module.Free R (L × (Fin n → R)) := Module.Free.of_equiv e'.symm
  haveI : Module.Finite R (L × (Fin n → R)) := inferInstance
  haveI : Module.IsStablyFree R L := Module.IsStablyFree.of_free_prod R L (Fin n → R)
  haveI := Module.free_of_isStablyFree_of_invertible R L
  rw [← Pic.mk_eq_self (M := L)]
  exact Pic.mk_eq_one R L

end Invertible

section Rank

variable (R : Type u) [CommRing R] [IsDomain R]

/-- The rank `K₀(R) → ℤ` over the fraction field. -/
noncomputable def K0.rank : K0 R →+ ℤ :=
  (K0.equivInt (FractionRing R)).toAddMonoidHom.comp (K0.baseChange R (FractionRing R))

theorem K0.rank_cls (P : FGProj R) :
    K0.rank R (K0.cls P) = Module.finrank (FractionRing R) (FractionRing R ⊗[R] P.carrier) := by
  show K0.equivInt _ (K0.baseChange R (FractionRing R) (K0.cls P)) = _
  rw [K0.baseChange_cls, K0.equivInt_cls]
  rfl

theorem K0.rank_picCls (L : Pic R) : K0.rank R (picCls L) = 1 := by
  rw [picCls, K0.rank_cls]
  exact_mod_cast Module.Invertible.finrank_eq_one (R := FractionRing R)
    (FractionRing R ⊗[R] (L : Type u))

theorem K0.rank_regular : K0.rank R (K0.cls (FGProj.regular R)) = 1 := by
  rw [← picCls_one, K0.rank_picCls]

end Rank

section Dedekind

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

/-- A nonzero ideal `I` as an invertible submodule of the fraction field. -/
noncomputable def idealUnit (I : (Ideal R)⁰) : (Submodule R (FractionRing R))ˣ :=
  FractionalIdeal.unitsMulEquivSubmodule (FractionalIdeal.mk0 (FractionRing R) I)

noncomputable def idealUnitEquiv (I : (Ideal R)⁰) : (I : Ideal R) ≃ₗ[R] (idealUnit I).val :=
  (Submodule.equivMapOfInjective (Algebra.linearMap R (FractionRing R))
    (IsFractionRing.injective R (FractionRing R)) (I : Ideal R)).trans (LinearEquiv.ofEq _ _ rfl)

instance idealInvertible (I : (Ideal R)⁰) : Module.Invertible R (I : Ideal R) :=
  .congr (idealUnitEquiv I).symm

/-- Mathlib's isomorphism `Cl(R) ≅ Pic(R)` sends the class of `I` to the class of the module `I`. -/
theorem equivPic_mk0 (I : (Ideal R)⁰) :
    ClassGroup.equivPic R (ClassGroup.mk0 I) = Pic.mk R (I : Ideal R) := by
  have h : ClassGroup.mk0 I = QuotientGroup.mk (FractionalIdeal.mk0 (FractionRing R) I) := by
    rw [← ClassGroup.mk_mk0 (FractionRing R), ClassGroup.mk_def, FractionalIdeal.canonicalEquiv_self]
    rfl
  rw [h]
  show Pic.mk R (idealUnit I).val = _
  exact Pic.mk_eq_mk_iff.mpr ⟨(idealUnitEquiv I).symm⟩

/-- **LEM-002 in `K₀`.** `[I] + [J] = [R] + [IJ]` for ideal classes. -/
theorem picCls_add (C D : ClassGroup R) :
    picCls (ClassGroup.equivPic R C) + picCls (ClassGroup.equivPic R D) =
      K0.cls (FGProj.regular R) + picCls (ClassGroup.equivPic R (C * D)) := by
  obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective D
  obtain ⟨I, rfl, hIJ⟩ :=
    ClassGroup.exists_mk0_eq_and_isCoprime C (nonZeroDivisors.coe_ne_zero J)
  rw [← map_mul ClassGroup.mk0, equivPic_mk0, equivPic_mk0, equivPic_mk0, picCls_mk, picCls_mk,
    picCls_mk, ← K0.cls_sum, ← K0.cls_sum]
  exact K0.cls_congr (coprimeEquiv hIJ)

variable (R)

/-- `Cl(R) → K₀(R)`, `[I] ↦ [I] - [R]`. -/
noncomputable def classHom : Additive (ClassGroup R) →+ K0 R where
  toFun C := picCls (ClassGroup.equivPic R C.toMul) - K0.cls (FGProj.regular R)
  map_zero' := by
    show picCls (ClassGroup.equivPic R 1) - _ = 0
    rw [map_one, picCls_one, sub_self]
  map_add' C D := by
    have h := picCls_add C.toMul D.toMul
    show picCls (ClassGroup.equivPic R (C.toMul * D.toMul)) - _ = _
    rw [eq_sub_of_add_eq' h.symm]
    abel

/-- `(n, [I]) ↦ n[R] + ([I] - [R])`. -/
noncomputable def dedekindHom : ℤ × Additive (ClassGroup R) →+ K0 R :=
  (zmultiplesHom _ (K0.cls (FGProj.regular R))).coprod (classHom R)

theorem dedekindHom_apply (n : ℤ) (C : ClassGroup R) :
    dedekindHom R (n, Additive.ofMul C) = n • K0.cls (FGProj.regular R) +
      (picCls (ClassGroup.equivPic R C) - K0.cls (FGProj.regular R)) := rfl

variable {R}

theorem dedekindHom_ideal (I : (Ideal R)⁰) :
    dedekindHom R (1, Additive.ofMul (ClassGroup.mk0 I)) =
      K0.cls (FGProj.ofInvertible (I : Ideal R)) := by
  rw [dedekindHom_apply, equivPic_mk0, picCls_mk, one_zsmul, add_sub_cancel]

/-- **LEM-005 (Steinitz) in `K₀`.** The classes of f.g. projectives are in the image. -/
theorem cls_mem_range_dedekindHom : ∀ (n : ℕ) (P : FGProj R),
    Module.finrank R P.carrier = n → K0.cls P ∈ (dedekindHom R).range := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hn
  rcases subsingleton_or_nontrivial P.carrier with hP | hP
  · have : K0.cls P = 0 := by
      rw [← K0.cls_zero]
      exact K0.cls_congr (LinearEquiv.ofSubsingleton (P.carrier) (PUnit.{u + 1}))
    rw [this]
    exact zero_mem _
  · obtain ⟨x, hx⟩ := exists_ne (0 : P.carrier)
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual R P.carrier, f x ≠ 0 := by
      by_contra h
      push Not at h
      exact hx ((Module.forall_dual_apply_eq_zero_iff R x).mp h)
    have hI : LinearMap.range f ≠ ⊥ := by
      intro h
      have : f x ∈ LinearMap.range f := ⟨x, rfl⟩
      rw [h, Submodule.mem_bot] at this
      exact hf this
    obtain ⟨I, hIf⟩ : ∃ I : (Ideal R)⁰, (I : Ideal R) = LinearMap.range f :=
      ⟨⟨LinearMap.range f, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩, rfl⟩
    have hIproj : Module.Projective R (LinearMap.range f) :=
      Module.Projective.of_equiv (LinearEquiv.ofEq _ _ hIf)
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
      f.surjective_rangeRestrict
    let e := splitOff f.rangeRestrict s fun r => DFunLike.congr_fun hs r
    have : Module.Finite R (LinearMap.ker f.rangeRestrict) :=
      Module.Finite.of_surjective ((LinearMap.snd R _ _).comp e.toLinearMap)
        (Prod.snd_surjective.comp e.surjective)
    have : Module.Projective R (LinearMap.ker f.rangeRestrict) :=
      Module.Projective.of_split (e.symm.toLinearMap.comp (LinearMap.inr R _ _))
        ((LinearMap.snd R _ _).comp e.toLinearMap) (by ext x; simp)
    let Q : FGProj R :=
      ⟨LinearMap.ker f.rangeRestrict, inferInstance, inferInstance, inferInstance, inferInstance⟩
    have hcls : K0.cls P = K0.cls (FGProj.ofInvertible (I : Ideal R)) + K0.cls Q := by
      rw [← K0.cls_sum]
      exact K0.cls_congr (e.trans ((LinearEquiv.ofEq _ _ hIf.symm).prodCongr (LinearEquiv.refl R _)))
    have hrank := LinearMap.finrank_range_add_finrank_ker f
    have hpos : 0 < Module.finrank R (LinearMap.range f) := by
      have : Nontrivial (LinearMap.range f) := Submodule.nontrivial_iff_ne_bot.mpr hI
      exact Module.finrank_pos
    have hker : Module.finrank R Q.carrier = Module.finrank R (LinearMap.ker f) := by
      show Module.finrank R (LinearMap.ker f.rangeRestrict) = _
      rw [LinearMap.ker_rangeRestrict]
    rw [hcls]
    exact add_mem ⟨_, dedekindHom_ideal I⟩ (ih _ (by omega) Q rfl)

theorem dedekindHom_surjective : Function.Surjective (dedekindHom R) := by
  have h : (dedekindHom R).range = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨⟨a, b⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (V R))).surj x
    obtain ⟨⟨B⟩, _⟩ := b
    obtain ⟨A⟩ := a
    have h' : x + K0.cls B = K0.cls A := h
    rw [eq_sub_of_add_eq h']
    exact sub_mem (cls_mem_range_dedekindHom _ A rfl) (cls_mem_range_dedekindHom _ B rfl)
  exact AddMonoidHom.range_eq_top.mp h

/-- The first coordinate is the rank. -/
theorem rank_dedekindHom (x : ℤ × Additive (ClassGroup R)) :
    K0.rank R (dedekindHom R x) = x.1 := by
  obtain ⟨n, C⟩ := x
  show K0.rank R (dedekindHom R (n, Additive.ofMul C.toMul)) = n
  rw [dedekindHom_apply, map_add, map_sub, map_zsmul, K0.rank_picCls, K0.rank_regular]
  simp

theorem dedekindHom_injective : Function.Injective (dedekindHom R) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨n, C⟩ h
  have hn : n = 0 := by
    have := rank_dedekindHom (n, C)
    rw [h, map_zero] at this
    exact this.symm
  subst hn
  change dedekindHom R (0, Additive.ofMul C.toMul) = 0 at h
  rw [dedekindHom_apply, zero_zsmul, zero_add, sub_eq_zero] at h
  have h1 := picCls_injective_one h
  have h2 : C.toMul = 1 := (map_eq_one_iff _ (ClassGroup.equivPic R).injective).mp h1
  exact Prod.ext rfl h2

variable (R)

/-- **THM-010.** `K₀(R) ≃+ ℤ ⊕ Cl(R)` for a Dedekind domain. -/
noncomputable def K0.equivDedekind : K0 R ≃+ ℤ × Additive (ClassGroup R) :=
  (AddEquiv.ofBijective (dedekindHom R)
    ⟨dedekindHom_injective, dedekindHom_surjective⟩).symm

/-- `[I] ↦ (1, [I])` for a nonzero ideal. -/
theorem K0.equivDedekind_ideal (I : (Ideal R)⁰) :
    K0.equivDedekind R (K0.cls (FGProj.ofInvertible (I : Ideal R))) =
      (1, Additive.ofMul (ClassGroup.mk0 I)) := by
  rw [K0.equivDedekind, AddEquiv.symm_apply_eq]
  exact (dedekindHom_ideal I).symm

/-- `[R] ↦ (1, 0)`. -/
theorem K0.equivDedekind_regular :
    K0.equivDedekind R (K0.cls (FGProj.regular R)) = (1, 0) := by
  rw [K0.equivDedekind, AddEquiv.symm_apply_eq]
  show _ = dedekindHom R (1, Additive.ofMul 1)
  rw [dedekindHom_apply, map_one, picCls_one, one_zsmul, add_sub_cancel]

/-- The first component is the rank over the fraction field. -/
theorem K0.equivDedekind_fst (x : K0 R) : (K0.equivDedekind R x).1 = K0.rank R x := by
  rw [← rank_dedekindHom]
  congr 1
  exact (AddEquiv.ofBijective (dedekindHom R) _).apply_symm_apply x

end Dedekind

section Definition

open FractionalIdeal

/-- The two definitions of a Dedekind domain agree: Mathlib's (noetherian, integrally closed,
dimension at most one) and the one of THM-010 on paper, that every nonzero ideal `I` has an
`R`-submodule `J` of the fraction field with `I J = R`. Fields satisfy both conditions; the
paper excludes them. -/
theorem isDedekindDomain_iff_invertible (R : Type u) [CommRing R] [IsDomain R] :
    IsDedekindDomain R ↔ ∀ I : Ideal R, I ≠ ⊥ → ∃ J : Submodule R (FractionRing R),
      IsLocalization.coeSubmodule (FractionRing R) I * J = 1 := by
  rw [isDedekindDomain_iff_mul_inv_cancel (K := FractionRing R)]
  constructor
  · intro h I hI
    refine ⟨((I : FractionalIdeal R⁰ (FractionRing R))⁻¹ : FractionalIdeal R⁰ (FractionRing R)), ?_⟩
    have h1 := h I (coeIdeal_ne_zero.2 hI)
    change ((I : FractionalIdeal R⁰ (FractionRing R)) : Submodule R (FractionRing R)) * _ = 1
    rw [← FractionalIdeal.coe_mul, h1, FractionalIdeal.coe_one]
  · intro h I hI
    obtain ⟨a, A, ha, rfl⟩ := exists_eq_spanSingleton_mul I
    have hA : A ≠ ⊥ := by
      rintro rfl
      exact hI (by simp)
    obtain ⟨J, hJ⟩ := h A hA
    obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
    have hfrac : IsFractional R⁰ J := by
      refine ⟨b, mem_nonZeroDivisors_of_ne_zero hb0, fun y hy => ?_⟩
      have h2 : algebraMap R (FractionRing R) b * y ∈ (1 : Submodule R (FractionRing R)) := by
        rw [← hJ]
        exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hb) hy
      rw [Algebra.smul_def]
      exact Submodule.mem_one.1 h2
    rw [mul_inv_cancel_iff]
    have ha' : algebraMap R (FractionRing R) a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 ha
    obtain ⟨J', hJ'⟩ : ∃ J' : FractionalIdeal R⁰ (FractionRing R),
        (J' : Submodule R (FractionRing R)) = J := ⟨⟨J, hfrac⟩, rfl⟩
    have hAJ : (A : FractionalIdeal R⁰ (FractionRing R)) * J' = 1 := by
      apply coeToSubmodule_injective
      change (((A : FractionalIdeal R⁰ (FractionRing R)) * J' :
        FractionalIdeal R⁰ (FractionRing R)) : Submodule R (FractionRing R)) =
        ((1 : FractionalIdeal R⁰ (FractionRing R)) : Submodule R (FractionRing R))
      rw [FractionalIdeal.coe_mul, FractionalIdeal.coe_one, hJ']
      exact hJ
    refine ⟨spanSingleton R⁰ (algebraMap R (FractionRing R) a) * J', ?_⟩
    rw [mul_mul_mul_comm, hAJ, spanSingleton_mul_spanSingleton, inv_mul_cancel₀ ha',
      spanSingleton_one, one_mul]

end Definition

end KTheoryLab
