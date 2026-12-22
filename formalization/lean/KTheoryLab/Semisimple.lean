/-
K-Theory Research Lab — THM-003 and THM-011a in general, and products of local rings.

* `V.semisimpleModel D d : V(∏ᵢ M_{dᵢ}(Dᵢ)) ≃+ ℕʳ`, regular module ↦ `d`;
* `K0.semisimple`: for every semisimple ring `A` there are `r`, sizes `dᵢ ≥ 1` and division
  rings `Dᵢ` with `A ≅ ∏ᵢ M_{dᵢ}(Dᵢ)`, and an isomorphism `θ : K₀(A) ≃+ ℤʳ` with
  `θ[A] = d`, `θ(K₀(A)⁺) = ℕʳ`, and `P` simple iff `θ[P]` is a standard basis vector.
  (Wedderburn–Artin is Mathlib's.)
* `K0.piDivision`: `K₀(∏ᵢ Dᵢ) ≃+ ℤʳ` for division rings (THM-003), `[1] ↦ (1,…,1)`;
* `K0.localProduct`: the same for a ring isomorphic to a finite product of local rings.
-/
import KTheoryLab.RingIso
import KTheoryLab.Matrix
import KTheoryLab.LocalNC
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

universe u

namespace KTheoryLab

open Algebra (GrothendieckAddGroup)

section Model

variable {r : ℕ} (D : Fin r → Type u) [∀ i, DivisionRing (D i)] (d : Fin r → ℕ)
  [∀ i, NeZero (d i)]

/-- `V(Mₙ(D)) ≃+ ℕ`: `⟨M⟩ ↦ dim_D (E₀₀ M)`. -/
noncomputable def V.matrixNat (D : Type u) [DivisionRing D] (n : ℕ) [NeZero n] :
    V (Matrix (Fin n) (Fin n) D) ≃+ ℕ :=
  (V.matrixEquiv D n).symm.trans (V.dimEquiv D)

theorem V.matrixNat_regular (D : Type u) [DivisionRing D] (n : ℕ) [NeZero n] :
    V.matrixNat D n (V.mk (FGProj.regular (Matrix (Fin n) (Fin n) D))) = n := by
  have h : (V.matrixEquiv D n).symm (V.mk (FGProj.regular (Matrix (Fin n) (Fin n) D))) =
      V.mk (FGProj.free D n) := by
    rw [AddEquiv.symm_apply_eq]
    exact Quotient.sound ⟨regularEquivCol D n⟩
  rw [V.matrixNat, AddEquiv.trans_apply, h]
  exact Module.finrank_fin_fun D

/-- `V(∏ᵢ M_{dᵢ}(Dᵢ)) ≃+ ℕʳ`. -/
noncomputable def V.semisimpleModel :
    V (∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) ≃+ (Fin r → ℕ) :=
  (V.piFin _).trans (AddEquiv.piCongrRight fun i => V.matrixNat (D i) (d i))

theorem V.semisimpleModel_regular :
    V.semisimpleModel D d (V.mk (FGProj.regular _)) = d := by
  rw [V.semisimpleModel, AddEquiv.trans_apply, V.piFin_regular]
  funext i
  exact V.matrixNat_regular (D i) (d i)

end Model

section Simple

variable {A : Type u} [Ring A]

theorem V.mk_eq_zero_iff (P : FGProj A) : V.mk P = 0 ↔ Subsingleton P.carrier := by
  constructor
  · intro h
    obtain ⟨e⟩ := Quotient.exact h
    exact e.toEquiv.subsingleton (β := PUnit.{u + 1})
  · intro h
    exact Quotient.sound ⟨LinearEquiv.ofSubsingleton (P.carrier) (PUnit.{u + 1})⟩

/-- Over a semisimple ring, `P` is simple iff `⟨P⟩` is a nonzero indecomposable element of
the monoid `V(A)`. -/
theorem isSimpleModule_iff_atom [IsSemisimpleRing A] (P : FGProj A) :
    IsSimpleModule A P.carrier ↔
      V.mk P ≠ 0 ∧ ∀ x y : V A, V.mk P = x + y → x = 0 ∨ y = 0 := by
  constructor
  · intro hP
    refine ⟨fun h => ?_, ?_⟩
    · haveI := (V.mk_eq_zero_iff P).mp h
      haveI := IsSimpleModule.nontrivial A P.carrier
      exact not_subsingleton P.carrier inferInstance
    · rintro ⟨X⟩ ⟨Y⟩ h
      obtain ⟨e⟩ := Quotient.exact h
      change P.carrier ≃ₗ[A] X.carrier × Y.carrier at e
      let f : P.carrier →ₗ[A] X.carrier := (LinearMap.fst A _ _).comp e.toLinearMap
      have hf : ∀ x, f x = (e x).1 := fun _ => rfl
      rcases eq_bot_or_eq_top (LinearMap.ker f) with hk | hk
      · right
        refine (V.mk_eq_zero_iff Y).mpr ⟨fun a b => ?_⟩
        have key : ∀ y : Y.carrier, y = 0 := by
          intro y
          have hm : e.symm (0, y) ∈ LinearMap.ker f := by
            rw [LinearMap.mem_ker, hf, e.apply_symm_apply]
          rw [hk, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hm
          exact congrArg Prod.snd hm
        rw [key a, key b]
      · left
        refine (V.mk_eq_zero_iff X).mpr ⟨fun a b => ?_⟩
        have key : ∀ x : X.carrier, x = 0 := by
          intro x
          have hm : e.symm (x, 0) ∈ LinearMap.ker f := hk ▸ Submodule.mem_top
          rw [LinearMap.mem_ker, hf, e.apply_symm_apply] at hm
          exact hm
        rw [key a, key b]
  · rintro ⟨h0, h⟩
    haveI : Nontrivial P.carrier :=
      not_subsingleton_iff_nontrivial.mp fun hs => h0 ((V.mk_eq_zero_iff P).mpr hs)
    haveI : Nontrivial (Submodule A P.carrier) := inferInstance
    refine isSimpleModule_iff A P.carrier |>.mpr ⟨fun S => ?_⟩
    obtain ⟨T, hT⟩ := exists_isCompl S
    let e := Submodule.prodEquivOfIsCompl S T hT
    haveI : Module.Finite A S := Module.Finite.of_surjective
      ((LinearMap.fst A S T).comp e.symm.toLinearMap)
      (Prod.fst_surjective.comp e.symm.surjective)
    haveI : Module.Finite A T := Module.Finite.of_surjective
      ((LinearMap.snd A S T).comp e.symm.toLinearMap)
      (Prod.snd_surjective.comp e.symm.surjective)
    haveI : Module.Projective A S := Module.Projective.of_split
      (e.toLinearMap.comp (LinearMap.inl A S T)) ((LinearMap.fst A S T).comp e.symm.toLinearMap)
      (LinearMap.ext fun x => by
        show (e.symm (e (x, 0))).1 = x
        rw [e.symm_apply_apply])
    haveI : Module.Projective A T := Module.Projective.of_split
      (e.toLinearMap.comp (LinearMap.inr A S T)) ((LinearMap.snd A S T).comp e.symm.toLinearMap)
      (LinearMap.ext fun x => by
        show (e.symm (e (0, x))).2 = x
        rw [e.symm_apply_apply])
    let X : FGProj A := ⟨S, inferInstance, inferInstance, inferInstance, inferInstance⟩
    let Y : FGProj A := ⟨T, inferInstance, inferInstance, inferInstance, inferInstance⟩
    rcases h (V.mk X) (V.mk Y) (Quotient.sound ⟨e.symm⟩) with hX | hY
    · left
      haveI : Subsingleton S := (V.mk_eq_zero_iff X).mp hX
      exact Submodule.eq_bot_of_subsingleton
    · right
      haveI : Subsingleton T := (V.mk_eq_zero_iff Y).mp hY
      have hT0 : T = ⊥ := Submodule.eq_bot_of_subsingleton
      rw [hT0] at hT
      exact eq_top_of_isCompl_bot hT

/-- The nonzero indecomposable elements of `ℕʳ` are the standard basis vectors. -/
theorem nat_pi_atom_iff {r : ℕ} (v : Fin r → ℕ) :
    (v ≠ 0 ∧ ∀ x y, v = x + y → x = 0 ∨ y = 0) ↔ ∃ i, v = Pi.single i 1 := by
  constructor
  · rintro ⟨h0, h⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
    refine ⟨i, ?_⟩
    have hle : Pi.single i 1 ≤ v := by
      intro j
      by_cases hj : j = i
      · subst hj
        simpa using Nat.one_le_iff_ne_zero.mpr hi
      · simp [hj]
    rcases h (Pi.single i 1) (fun j => v j - (Pi.single i 1 : Fin r → ℕ) j)
      (funext fun j => (Nat.add_sub_cancel' (hle j)).symm) with h1 | h1
    · exact absurd (congrFun h1 i) (by simp)
    · exact funext fun j => le_antisymm (Nat.sub_eq_zero_iff_le.mp (congrFun h1 j)) (hle j)
  · rintro ⟨i, rfl⟩
    refine ⟨fun h => absurd (congrFun h i) (by simp), fun x y h => ?_⟩
    have hoff : ∀ j, j ≠ i → x j = 0 ∧ y j = 0 := by
      intro j hj
      have := congrFun h j
      simp only [Pi.single_eq_of_ne hj, Pi.add_apply] at this
      omega
    have hon := congrFun h i
    simp only [Pi.single_eq_same, Pi.add_apply] at hon
    rcases Nat.eq_zero_or_pos (x i) with hx | hx
    · left
      funext j
      by_cases hj : j = i
      · rw [hj, hx]; rfl
      · exact (hoff j hj).1
    · right
      funext j
      by_cases hj : j = i
      · rw [hj]
        show y i = 0
        omega
      · exact (hoff j hj).2

end Simple

section Theorems

/-- **THM-011a.** Ordered `K₀` of a semisimple ring, with the regular class and the simple
modules. -/
theorem K0.semisimple (A : Type u) [Ring A] [IsSemisimpleRing A] :
    ∃ (r : ℕ) (D : Fin r → Type u) (_ : ∀ i, DivisionRing (D i)) (d : Fin r → ℕ)
      (θ : K0 A ≃+ (Fin r → ℤ)),
      (∀ i, d i ≠ 0) ∧
      Nonempty (A ≃+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) ∧
      θ (K0.cls (FGProj.regular A)) = (fun i => (d i : ℤ)) ∧
      Set.range (fun v : V A => θ (GrothendieckAddGroup.of v)) = {x | ∀ i, 0 ≤ x i} ∧
      ∀ P : FGProj A, IsSimpleModule A P.carrier ↔ ∃ i, θ (K0.cls P) = Pi.single i 1 := by
  obtain ⟨r, D, d, hD, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing A
  let φ : V A ≃+ (Fin r → ℕ) := (V.ringEquiv e).trans (V.semisimpleModel D d)
  refine ⟨r, D, hD, d, grPiNatEquiv φ, fun i => (hd i).out, ⟨e⟩, ?_, grPiNatEquiv_cone φ, ?_⟩
  · rw [K0.cls, grPiNatEquiv_of]
    have : φ (V.mk (FGProj.regular A)) = d := by
      show V.semisimpleModel D d (V.ringEquiv e _) = d
      rw [V.ringEquiv_regular, V.semisimpleModel_regular]
    rw [this]
  · intro P
    have h1 : (V.mk P ≠ 0 ∧ ∀ x y : V A, V.mk P = x + y → x = 0 ∨ y = 0) ↔
        (φ (V.mk P) ≠ 0 ∧ ∀ x y, φ (V.mk P) = x + y → x = 0 ∨ y = 0) := by
      refine and_congr (not_congr (map_eq_zero_iff φ φ.injective).symm) ⟨?_, ?_⟩
      · intro h x y hxy
        have := h (φ.symm x) (φ.symm y) (φ.injective (by simpa using hxy))
        simpa using this
      · intro h x y hxy
        have := h (φ x) (φ y) (by rw [hxy, map_add])
        simpa using this
    rw [isSimpleModule_iff_atom, h1, nat_pi_atom_iff]
    refine exists_congr fun i => ?_
    rw [K0.cls, grPiNatEquiv_of]
    constructor
    · intro h
      rw [h]
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    · intro h
      funext j
      have := congrFun h j
      by_cases hj : j = i
      · subst hj; simpa using this
      · simpa [hj] using this

variable {r : ℕ} (L : Fin r → Type u) [∀ i, Ring (L i)] [∀ i, IsLocalRing (L i)]
  {A : Type u} [Ring A]

/-- `V(A) ≃+ ℕʳ` (ranks) when `A` is a product of `r` local rings. -/
noncomputable def V.localProduct (e : A ≃+* ∀ i, L i) : V A ≃+ (Fin r → ℕ) :=
  (V.ringEquiv e).trans <| (V.piFin L).trans <|
    AddEquiv.piCongrRight fun i => V.equivNatLocal (L i)

/-- `K₀(A) ≃+ ℤʳ` when `A` is a product of `r` local rings (not necessarily commutative). -/
noncomputable def K0.localProduct (e : A ≃+* ∀ i, L i) : K0 A ≃+ (Fin r → ℤ) :=
  grPiNatEquiv (V.localProduct L e)

theorem K0.localProduct_regular (e : A ≃+* ∀ i, L i) :
    K0.localProduct L e (K0.cls (FGProj.regular A)) = 1 := by
  rw [K0.localProduct, K0.cls, grPiNatEquiv_of]
  have : V.localProduct L e (V.mk (FGProj.regular A)) = 1 := by
    rw [V.localProduct, AddEquiv.trans_apply, AddEquiv.trans_apply, V.ringEquiv_regular,
      V.piFin_regular]
    funext i
    exact V.equivNatLocal_regular (L i)
  rw [this]
  funext i
  simp

theorem K0.localProduct_cone (e : A ≃+* ∀ i, L i) :
    Set.range (fun v : V A => K0.localProduct L e (GrothendieckAddGroup.of v)) =
      {x | ∀ i, 0 ≤ x i} :=
  grPiNatEquiv_cone _

/-- A division ring is local. -/
theorem isLocalRing_of_divisionRing (D : Type u) [DivisionRing D] : IsLocalRing D :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    by_cases h : a = 0
    · right; rw [h, sub_zero]; exact isUnit_one
    · left; exact isUnit_iff_ne_zero.mpr h

/-- **THM-003.** `K₀(D₁ × ⋯ × D_r) ≃+ ℤʳ` for division rings, in particular fields. -/
noncomputable def K0.piDivision (D : Fin r → Type u) [∀ i, DivisionRing (D i)] :
    K0 (∀ i, D i) ≃+ (Fin r → ℤ) :=
  haveI := fun i => isLocalRing_of_divisionRing (D i)
  K0.localProduct D (RingEquiv.refl _)

theorem K0.piDivision_regular (D : Fin r → Type u) [∀ i, DivisionRing (D i)] :
    K0.piDivision D (K0.cls (FGProj.regular _)) = 1 :=
  haveI := fun i => isLocalRing_of_divisionRing (D i)
  K0.localProduct_regular D _

end Theorems

end KTheoryLab
