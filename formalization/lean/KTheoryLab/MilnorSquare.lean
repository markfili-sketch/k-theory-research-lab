/-
K-Theory Research Lab — patching of projective modules over a Milnor square.

A commutative square of commutative rings

      R --π--> S
      |ε       |p
      Z --q--> k

is a Milnor square here if `R` is the fibre product `S ×ₖ Z` and `p`, `q` are onto.
For `k` a field such that every unit of `k` lifts to a unit of `S`, and `K₀(Z) → K₀(k)`
injective, we prove that `π_* : K₀(R) → K₀(S)` is an isomorphism (`K0.milnorEquiv`).

This is the special case of the Mayer–Vietoris sequence used for Rim's theorem (THM-023); it is
proved from scratch, not cited:
* `Patch H c`: the `R`-module `{(x, z) ∈ Q × Z^κ : c(x) = q(z)}` glued along `c : Q → k^κ`;
* `Patch.free`: it is free if `c` lifts to an isomorphism `Q ≅ S^κ`, and `exists_lift` gives such
  a lift when `Q ≅ S^κ` (Gaussian elimination over `k`, lifting transvections and units);
* surjectivity: `Patch c ⊕ Patch c' ≅ Patch (c ⊕ c')` is free if `Q ⊕ Q'` is, so the patched
  module is projective, and `S ⊗ Patch c ≅ Q`;
* injectivity: a projective `P` with `S ⊗ P` and `Z ⊗ P` free is the patch of `S ⊗ P` and `Z^κ`.
-/
import KTheoryLab.Functor
import KTheoryLab.Local
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.FiniteType

universe u

namespace KTheoryLab

open Algebra (GrothendieckAddGroup)
open TensorProduct

variable {R S Z k : Type u} [CommRing R] [CommRing S] [CommRing Z] [Field k]

/-- `R = S ×ₖ Z` with both maps to `k` onto. -/
structure IsMilnorSquare (π : R →+* S) (ε : R →+* Z) (p : S →+* k) (q : Z →+* k) : Prop where
  comm : ∀ r, p (π r) = q (ε r)
  patch : ∀ s z, p s = q z → ∃ r, π r = s ∧ ε r = z
  inj : ∀ r, π r = 0 → ε r = 0 → r = 0
  surj_p : Function.Surjective p
  surj_q : Function.Surjective q

variable {π : R →+* S} {ε : R →+* Z} {p : S →+* k} {q : Z →+* k}

theorem IsMilnorSquare.surj_π (H : IsMilnorSquare π ε p q) : Function.Surjective π := fun s => by
  obtain ⟨z, hz⟩ := H.surj_q (p s)
  obtain ⟨r, hr, -⟩ := H.patch s z hz.symm
  exact ⟨r, hr⟩

theorem IsMilnorSquare.surj_ε (H : IsMilnorSquare π ε p q) : Function.Surjective ε := fun z => by
  obtain ⟨s, hs⟩ := H.surj_p (q z)
  obtain ⟨r, -, hr⟩ := H.patch s z hs
  exact ⟨r, hr⟩

section Patch

variable {κ κ' : Type} {Q Q' : Type u} [AddCommGroup Q] [Module S Q] [AddCommGroup Q'] [Module S Q']

/-- The additive group of pairs `(x, z)` with `c(x) = q(z)`. -/
def patchSub (q : Z →+* k) (c : Q →ₛₗ[p] (κ → k)) : AddSubgroup (Q × (κ → Z)) where
  carrier := {x | ∀ i, c x.1 i = q (x.2 i)}
  zero_mem' i := by simp
  add_mem' {x y} hx hy i := by
    show c (x.1 + y.1) i = q (x.2 i + y.2 i)
    rw [map_add, map_add, Pi.add_apply, hx i, hy i]
  neg_mem' {x} hx i := by
    show c (-x.1) i = q (-x.2 i)
    rw [map_neg, map_neg, Pi.neg_apply, hx i]

/-- The module glued from `Q` and `Z^κ` along `c`. -/
def Patch (_ : IsMilnorSquare π ε p q) (c : Q →ₛₗ[p] (κ → k)) : Type u := patchSub q c

variable (H : IsMilnorSquare π ε p q)

namespace Patch

instance (c : Q →ₛₗ[p] (κ → k)) : AddCommGroup (Patch H c) :=
  inferInstanceAs (AddCommGroup (patchSub q c))

instance (c : Q →ₛₗ[p] (κ → k)) : Module R (Patch H c) where
  smul r x := ⟨(π r • x.1.1, fun i => ε r * x.1.2 i), fun i => by
    show c (π r • x.1.1) i = q (ε r * x.1.2 i)
    rw [LinearMap.map_smulₛₗ, map_mul, ← H.comm, ← x.2 i]
    rfl⟩
  one_smul x := Subtype.ext (Prod.ext (by show π 1 • x.1.1 = _; rw [map_one, one_smul])
    (funext fun i => by show ε 1 * x.1.2 i = _; rw [map_one, one_mul]))
  mul_smul r s x := Subtype.ext (Prod.ext
    (by show π (r * s) • x.1.1 = π r • π s • x.1.1; rw [map_mul, mul_smul])
    (funext fun i => by show ε (r * s) * x.1.2 i = ε r * (ε s * x.1.2 i); rw [map_mul, mul_assoc]))
  smul_zero r := Subtype.ext (Prod.ext (smul_zero (π r)) (funext fun _ => mul_zero (ε r)))
  smul_add r x y := Subtype.ext (Prod.ext (smul_add (π r) _ _)
    (funext fun _ => mul_add (ε r) _ _))
  add_smul r s x := Subtype.ext (Prod.ext
    (by show π (r + s) • x.1.1 = π r • x.1.1 + π s • x.1.1; rw [map_add, add_smul])
    (funext fun i => by
      show ε (r + s) * x.1.2 i = ε r * x.1.2 i + ε s * x.1.2 i; rw [map_add, add_mul]))
  zero_smul x := Subtype.ext (Prod.ext (by show π 0 • x.1.1 = 0; rw [map_zero, zero_smul])
    (funext fun i => by show ε 0 * x.1.2 i = 0; rw [map_zero, zero_mul]))

/-- The projection to `Q`, linear over `π`. -/
def fst (c : Q →ₛₗ[p] (κ → k)) : Patch H c →ₛₗ[π] Q where
  toFun x := x.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fst_surjective (c : Q →ₛₗ[p] (κ → k)) : Function.Surjective (fst H c) := fun x => by
  choose z hz using fun i => H.surj_q (c x i)
  exact ⟨⟨(x, z), fun i => (hz i).symm⟩, rfl⟩

/-- Gluing with a lifted identification `Q ≅ S^κ` gives a free module. -/
theorem free (c : Q →ₛₗ[p] (κ → k)) (e : Q ≃ₗ[S] (κ → S)) (he : ∀ x i, c x i = p (e x i)) :
    Nonempty ((κ → R) ≃ₗ[R] Patch H c) := by
  let φ : (κ → R) →ₗ[R] Patch H c :=
    { toFun := fun v => ⟨(e.symm fun i => π (v i), fun i => ε (v i)), fun i => by
        show c (e.symm fun i => π (v i)) i = q (ε (v i))
        rw [he, e.apply_symm_apply, H.comm]⟩
      map_add' := fun v w => Subtype.ext (Prod.ext (by
          show e.symm (fun i => π (v i + w i)) = e.symm _ + e.symm _
          rw [← map_add]
          exact congrArg e.symm (funext fun i => map_add π _ _))
        (funext fun i => map_add ε _ _))
      map_smul' := fun r v => Subtype.ext (Prod.ext (by
          show e.symm (fun i => π (r * v i)) = π r • e.symm _
          rw [← map_smul]
          exact congrArg e.symm (funext fun i => map_mul π _ _))
        (funext fun i => map_mul ε _ _)) }
  refine ⟨LinearEquiv.ofBijective φ ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : e.symm (fun i => π (v i)) = 0 := congrArg (fun x : Patch H c => x.1.1) hv
    have h2 : (fun i => ε (v i)) = 0 := congrArg (fun x : Patch H c => x.1.2) hv
    rw [LinearEquiv.map_eq_zero_iff] at h1
    exact funext fun i => H.inj _ (congrFun h1 i) (congrFun h2 i)
  · intro x
    choose r h1 h2 using fun i => H.patch (e x.1.1 i) (x.1.2 i) (by rw [← he]; exact x.2 i)
    refine ⟨r, Subtype.ext (Prod.ext ?_ (funext h2))⟩
    show e.symm (fun i => π (r i)) = x.1.1
    rw [LinearEquiv.symm_apply_eq]
    exact funext h1

/-- `c ⊕ c'`. -/
def sumMap (c : Q →ₛₗ[p] (κ → k)) (c' : Q' →ₛₗ[p] (κ' → k)) : (Q × Q') →ₛₗ[p] (κ ⊕ κ' → k) where
  toFun x := Sum.elim (c x.1) (c' x.2)
  map_add' x y := by
    ext (i | i) <;> simp
  map_smul' r x := by
    ext (i | i) <;> simp

theorem sumMap_surjective {c : Q →ₛₗ[p] (κ → k)} {c' : Q' →ₛₗ[p] (κ' → k)}
    (h : Function.Surjective c) (h' : Function.Surjective c') :
    Function.Surjective (sumMap c c') := fun v => by
  obtain ⟨x, hx⟩ := h fun i => v (Sum.inl i)
  obtain ⟨y, hy⟩ := h' fun i => v (Sum.inr i)
  refine ⟨(x, y), ?_⟩
  ext (i | i)
  · exact congrFun hx i
  · exact congrFun hy i

/-- Gluing commutes with direct sums. -/
def prodEquiv (c : Q →ₛₗ[p] (κ → k)) (c' : Q' →ₛₗ[p] (κ' → k)) :
    Patch H (sumMap c c') ≃ₗ[R] Patch H c × Patch H c' where
  toFun x := (⟨(x.1.1.1, fun i => x.1.2 (Sum.inl i)), fun i => x.2 (Sum.inl i)⟩,
    ⟨(x.1.1.2, fun i => x.1.2 (Sum.inr i)), fun i => x.2 (Sum.inr i)⟩)
  invFun y := ⟨((y.1.1.1, y.2.1.1), Sum.elim y.1.1.2 y.2.1.2), by
    rintro (i | i)
    · exact y.1.2 i
    · exact y.2.2 i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext (Prod.ext rfl (by ext (i | i) <;> rfl))
  right_inv _ := rfl

end Patch

end Patch

section Lift

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `GL_κ(S) → GL_κ(k)` is onto if `S → k` and `Sˣ → kˣ` are. -/
theorem exists_matrix_lift (hp : Function.Surjective p) (hu : ∀ a : kˣ, ∃ u : Sˣ, p u = a)
    (M : Matrix κ κ k) (hM : M.det ≠ 0) :
    ∃ U : (Matrix κ κ S)ˣ, (U : Matrix κ κ S).map p = M := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M => ∃ U : (Matrix κ κ S)ˣ, (U : Matrix κ κ S).map p = M) M hM ?_ ?_ ?_
  · intro D hD
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hD
    choose u h using fun i => hu (Units.mk0 (D i) (hD i (Finset.mem_univ i)))
    refine ⟨⟨Matrix.diagonal fun i => (u i : S), Matrix.diagonal fun i => ((u i)⁻¹ : Sˣ),
      by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩, ?_⟩
    show (Matrix.diagonal fun i => (u i : S)).map p = _
    rw [Matrix.diagonal_map (map_zero p)]
    exact congrArg Matrix.diagonal (funext h)
  · rintro ⟨i, j, hij, a⟩
    obtain ⟨b, rfl⟩ := hp a
    refine ⟨⟨Matrix.transvection i j b, Matrix.transvection i j (-b),
      by rw [Matrix.transvection_mul_transvection_same _ _ hij, add_neg_cancel,
        Matrix.transvection_zero],
      by rw [Matrix.transvection_mul_transvection_same _ _ hij, neg_add_cancel,
        Matrix.transvection_zero]⟩, ?_⟩
    show (Matrix.transvection i j b).map p = Matrix.transvection i j (p b)
    ext a b
    simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply, apply_ite p]
  · rintro A B - - ⟨U, rfl⟩ ⟨W, rfl⟩
    exact ⟨U * W, by rw [Units.val_mul, Matrix.map_mul]⟩

/-- A surjective `p`-semilinear map `S^κ → k^κ` lifts to an automorphism of `S^κ`. -/
theorem exists_lift (hp : Function.Surjective p) (hu : ∀ a : kˣ, ∃ u : Sˣ, p u = a)
    (c : (κ → S) →ₛₗ[p] (κ → k)) (hc : Function.Surjective c) :
    ∃ e : (κ → S) ≃ₗ[S] (κ → S), ∀ x i, c x i = p (e x i) := by
  let C : Matrix κ κ k := Matrix.of fun i j => c (Pi.single j 1) i
  have hC : ∀ x, c x = C.mulVec fun i => p (x i) := by
    intro x
    have hx : x = ∑ j, x j • (Pi.single j 1 : κ → S) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    ext i
    conv_lhs => rw [hx]
    rw [map_sum, Finset.sum_apply]
    simp only [LinearMap.map_smulₛₗ, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, C,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hsurj : Function.Surjective C.mulVec := fun v => by
    obtain ⟨x, hx⟩ := hc v
    exact ⟨fun i => p (x i), by rw [← hC, hx]⟩
  have hdet : C.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det C).mp (Matrix.mulVec_surjective_iff_isUnit.mp hsurj)).ne_zero
  obtain ⟨U, hU⟩ := exists_matrix_lift hp hu C hdet
  refine ⟨LinearEquiv.ofLinear (Matrix.mulVecLin U.val) (Matrix.mulVecLin U.inv) ?_ ?_, ?_⟩
  · rw [← Matrix.mulVecLin_mul, U.val_inv, Matrix.mulVecLin_one]
  · rw [← Matrix.mulVecLin_mul, U.inv_val, Matrix.mulVecLin_one]
  · intro x i
    rw [hC, ← hU]
    show _ = p ((U.val.mulVec x) i)
    rw [RingHom.map_mulVec]
    rfl

end Lift

section Aux

/-- `Rᵐ × Rⁿ ≅ Rᵐ⁺ⁿ`. -/
def powAdd (R : Type u) [Ring R] (m n : ℕ) :
    ((Fin m → R) × (Fin n → R)) ≃ₗ[R] (Fin (m + n) → R) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) R R).symm.trans
    (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)

/-- `(X × Y) × W ≅ (X × W) × Y`. -/
def prodSwapRight (R : Type u) [Ring R] (X Y W : Type u) [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup W] [Module R W] :
    ((X × Y) × W) ≃ₗ[R] (X × W) × Y where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end Aux

section Glue

/-- `P → S ⊗_R P` is onto if `R → S` is. -/
theorem Ext.ι_surjective {A B : Type u} [Ring A] [Ring B] {f : A →+* B}
    (hf : Function.Surjective f) (P : Type u) [AddCommGroup P] [Module A P] :
    Function.Surjective (Ext.ι f P) := by
  have key : ∀ x : Ext f P, x ∈ AddMonoidHom.range (Ext.ι f P).toAddMonoidHom := by
    intro x
    obtain ⟨y, rfl⟩ := Ext.mkQ_surjective f P x
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul s a =>
      obtain ⟨r, rfl⟩ := hf s
      refine ⟨r • a, ?_⟩
      show Ext.mkQ f P (1 ⊗ₜ[ℤ] (r • a)) = _
      rw [← Ext.mkQ_rel, one_mul]
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  exact fun x => key x

/-- An element killed by `P → S ⊗_R P` is killed by `f ∘ φ` for every linear form `φ`. -/
theorem Ext.apply_dual_eq_zero {A B : Type u} [Ring A] [Ring B] {f : A →+* B}
    {P : Type u} [AddCommGroup P] [Module A P] {x : P} (hx : Ext.ι f P x = 0)
    (φ : P →ₗ[A] A) : f (φ x) = 0 := by
  let g : P →ₛₗ[f] B :=
    { toFun := fun y => f (φ y)
      map_add' := fun y z => by rw [map_add, map_add]
      map_smul' := fun r y => by rw [map_smul, smul_eq_mul, map_mul]; rfl }
  have h : Ext.lift g (Ext.ι f P x) = f (φ x) := Ext.lift_ι g x
  rw [← h, hx, map_zero]

/-- The generic gluing map `Q → k ⊗ Q ≅ kʳ`. -/
theorem exists_gluing (hp : Function.Surjective p) (Q : FGProj S) :
    ∃ c : Q.carrier →ₛₗ[p] (Fin (Module.finrank k (Ext p Q.carrier)) → k),
      Function.Surjective c := by
  let e := (Module.finBasis k (Ext p Q.carrier)).equivFun
  exact ⟨{ toFun := fun x => e (Ext.ι p _ x)
           map_add' := fun x y => by rw [map_add, map_add]
           map_smul' := fun r x => by rw [LinearMap.map_smulₛₗ, map_smul] },
    e.surjective.comp (Ext.ι_surjective hp _)⟩

variable (H : IsMilnorSquare π ε p q) (hu : ∀ a : kˣ, ∃ u : Sˣ, p u = a)
include H hu

/-- Every f.g. projective `S`-module is `S ⊗_R P` for a f.g. projective `R`-module `P`. -/
theorem exists_patched (Q : FGProj S) : ∃ P : FGProj R, Nonempty (Ext π P.carrier ≃ₗ[S] Q.carrier) := by
  obtain ⟨n, Q', ⟨e⟩⟩ := exists_complement Q
  obtain ⟨c, hc⟩ := exists_gluing H.surj_p Q
  obtain ⟨c', hc'⟩ := exists_gluing H.surj_p Q'
  generalize hr : Module.finrank k (Ext p Q.carrier) = r at c
  generalize hr' : Module.finrank k (Ext p Q'.carrier) = r' at c'
  obtain rfl : n = r + r' := by
    obtain ⟨g⟩ := Ext.free p n
    have h := (g.symm.trans ((Ext.congr (f := p) e).trans (Ext.prod p _ _))).finrank_eq
    rwa [Module.finrank_fin_fun, Module.finrank_prod, hr, hr'] at h
  let e₁ : (Fin r ⊕ Fin r' → S) ≃ₗ[S] Q.carrier × Q'.carrier :=
    (LinearEquiv.funCongrLeft S S finSumFinEquiv).symm.trans e
  let c₁ : (Fin r ⊕ Fin r' → S) →ₛₗ[p] (Fin r ⊕ Fin r' → k) :=
    (Patch.sumMap c c').comp e₁.toLinearMap
  obtain ⟨e₂, he₂⟩ := exists_lift H.surj_p hu c₁
    ((Patch.sumMap_surjective hc hc').comp e₁.surjective)
  obtain ⟨e₃⟩ := Patch.free H (Patch.sumMap c c') (e₁.symm.trans e₂) (fun x i => by
    rw [LinearEquiv.trans_apply, ← he₂]
    show _ = Patch.sumMap c c' (e₁ (e₁.symm x)) i
    rw [e₁.apply_symm_apply])
  let e₄ := e₃.trans (Patch.prodEquiv H c c')
  have proj₁ : Module.Projective R (Patch H c) := Module.Projective.of_split
    (e₄.symm.toLinearMap.comp (LinearMap.inl R _ _)) ((LinearMap.fst R _ _).comp e₄.toLinearMap)
    (LinearMap.ext fun x => by
      show (e₄ (e₄.symm (x, 0))).1 = x
      rw [e₄.apply_symm_apply])
  have proj₂ : Module.Projective R (Patch H c') := Module.Projective.of_split
    (e₄.symm.toLinearMap.comp (LinearMap.inr R _ _)) ((LinearMap.snd R _ _).comp e₄.toLinearMap)
    (LinearMap.ext fun x => by
      show (e₄ (e₄.symm (0, x))).2 = x
      rw [e₄.apply_symm_apply])
  have fin₁ : Module.Finite R (Patch H c) := Module.Finite.of_surjective
    ((LinearMap.fst R _ _).comp e₄.toLinearMap) (Prod.fst_surjective.comp e₄.surjective)
  have fin₂ : Module.Finite R (Patch H c') := Module.Finite.of_surjective
    ((LinearMap.snd R _ _).comp e₄.toLinearMap) (Prod.snd_surjective.comp e₄.surjective)
  let g : Ext π (Patch H c) →ₗ[S] Q.carrier := Ext.lift (Patch.fst H c)
  let g' : Ext π (Patch H c') →ₗ[S] Q'.carrier := Ext.lift (Patch.fst H c')
  have hg : Function.Surjective g := fun x => by
    obtain ⟨y, hy⟩ := Patch.fst_surjective H c x
    exact ⟨Ext.ι π _ y, (Ext.lift_ι _ y).trans hy⟩
  have hg' : Function.Surjective g' := fun x => by
    obtain ⟨y, hy⟩ := Patch.fst_surjective H c' x
    exact ⟨Ext.ι π _ y, (Ext.lift_ι _ y).trans hy⟩
  obtain ⟨e₅⟩ := Ext.free π (r + r')
  let w : (Q.carrier × Q'.carrier) ≃ₗ[S] Ext π (Patch H c) × Ext π (Patch H c') :=
    e.symm.trans <| e₅.symm.trans <|
      (Ext.congr (f := π) ((LinearEquiv.funCongrLeft R R finSumFinEquiv).trans e₄)).trans
        (Ext.prod π _ _)
  have hinj : Function.Injective ((g.prodMap g').comp w.toLinearMap) :=
    OrzechProperty.injective_of_surjective_endomorphism _ (by
      intro x
      obtain ⟨a, ha⟩ := hg x.1
      obtain ⟨b, hb⟩ := hg' x.2
      refine ⟨w.symm (a, b), ?_⟩
      show (g.prodMap g') (w (w.symm (a, b))) = x
      rw [w.apply_symm_apply]
      exact Prod.ext ha hb)
  refine ⟨⟨Patch H c, inferInstance, inferInstance, fin₁, proj₁⟩,
    ⟨LinearEquiv.ofBijective g ⟨fun a b hab => ?_, hg⟩⟩⟩
  have h := @hinj (w.symm (a, 0)) (w.symm (b, 0)) (by
    show (g.prodMap g') (w (w.symm (a, 0))) = (g.prodMap g') (w (w.symm (b, 0)))
    rw [w.apply_symm_apply, w.apply_symm_apply]
    exact Prod.ext hab rfl)
  exact congrArg Prod.fst (w.symm.injective h)

/-- A f.g. projective `P` with `S ⊗ P` and `Z ⊗ P` free of rank `n` is free of rank `n`. -/
theorem free_of_free {n : ℕ} (P : FGProj R) (e : Ext π P.carrier ≃ₗ[S] (Fin n → S))
    (f : Ext ε P.carrier ≃ₗ[Z] (Fin n → Z)) : Nonempty (P.carrier ≃ₗ[R] (Fin n → R)) := by
  let b : P.carrier → (Fin n → Z) := fun x => f (Ext.ι ε _ x)
  have b_add : ∀ x y, b (x + y) = b x + b y := fun x y => by
    show f _ = f _ + f _
    rw [map_add, map_add]
  have b_smul : ∀ (r : R) x, b (r • x) = ε r • b x := fun r x => by
    show f _ = ε r • f _
    rw [LinearMap.map_smulₛₗ, map_smul]
  have hb : Function.Surjective b := f.surjective.comp (Ext.ι_surjective H.surj_ε _)
  letI : Module S (Fin n → k) := Module.compHom _ p
  let c₀ : Ext π P.carrier →ₗ[S] (Fin n → k) := Ext.lift (f := π)
    { toFun := fun x i => q (b x i)
      map_add' := fun x y => by
        ext i
        rw [b_add, Pi.add_apply, map_add]
        rfl
      map_smul' := fun r x => by
        ext i
        rw [b_smul, Pi.smul_apply, smul_eq_mul, map_mul, ← H.comm]
        rfl }
  let c : Ext π P.carrier →ₛₗ[p] (Fin n → k) :=
    { toFun := c₀, map_add' := map_add c₀, map_smul' := fun s x => map_smul c₀ s x }
  have hcι : ∀ x i, c (Ext.ι π _ x) i = q (b x i) := fun x i =>
    congrFun (Ext.lift_ι (f := π) _ x) i
  have hc : Function.Surjective c := fun v => by
    choose z hz using fun i => H.surj_q (v i)
    obtain ⟨x, hx⟩ := hb z
    exact ⟨Ext.ι π _ x, funext fun i => by rw [hcι, hx, hz]⟩
  let Ψ : P.carrier →ₗ[R] Patch H c :=
    { toFun := fun x => ⟨(Ext.ι π _ x, b x), hcι x⟩
      map_add' := fun x y => Subtype.ext (Prod.ext (map_add _ x y) (b_add x y))
      map_smul' := fun r x => Subtype.ext
        (Prod.ext (LinearMap.map_smulₛₗ _ r x) (b_smul r x)) }
  have hΨ : Function.Bijective Ψ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have h1 : Ext.ι π _ x = 0 := congrArg (fun y : Patch H c => y.1.1) hx
      have h2 : Ext.ι ε _ x = 0 :=
        f.map_eq_zero_iff.mp (congrArg (fun y : Patch H c => y.1.2) hx)
      exact (Module.forall_dual_apply_eq_zero_iff R x).mp fun φ =>
        H.inj _ (Ext.apply_dual_eq_zero h1 φ) (Ext.apply_dual_eq_zero h2 φ)
    · rintro ⟨⟨a, z⟩, h⟩
      obtain ⟨y, rfl⟩ := Ext.ι_surjective H.surj_π _ a
      have h' : ∀ i, p 0 = q (z i - b y i) := fun i => by
        rw [map_zero, map_sub, ← hcι]
        exact (sub_eq_zero.mpr (h i).symm).symm
      choose m hm1 hm2 using fun i => H.patch 0 (z i - b y i) (h' i)
      choose w hw using fun i => hb (Pi.single i 1)
      have b_sum : b (∑ j, m j • w j) = ∑ j, ε (m j) • b (w j) := by
        have : ∀ s : Finset (Fin n), b (∑ j ∈ s, m j • w j) = ∑ j ∈ s, ε (m j) • b (w j) := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty]
            show f (Ext.ι ε _ 0) = 0
            rw [map_zero, map_zero]
          | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, b_add, b_smul, ih]
        exact this _
      refine ⟨y + ∑ j, m j • w j, Subtype.ext (Prod.ext ?_ ?_)⟩
      · show Ext.ι π _ (y + ∑ j, m j • w j) = Ext.ι π _ y
        rw [map_add, map_sum, Finset.sum_eq_zero, add_zero]
        intro j _
        rw [LinearMap.map_smulₛₗ, hm1, zero_smul]
      · show b (y + ∑ j, m j • w j) = z
        rw [b_add, b_sum]
        ext i
        rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single i]
        · rw [hw, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hm2]
          ring
        · intro j _ hj
          rw [hw, Pi.smul_apply, Pi.single_eq_of_ne hj.symm, smul_zero]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
  obtain ⟨e₂, he₂⟩ := exists_lift H.surj_p hu (c.comp e.symm.toLinearMap)
    (hc.comp e.symm.surjective)
  obtain ⟨e₃⟩ := Patch.free H c (e.trans e₂) (fun x i => by
    rw [LinearEquiv.trans_apply, ← he₂]
    show _ = c (e.symm (e x)) i
    rw [e.symm_apply_apply])
  exact ⟨(LinearEquiv.ofBijective Ψ hΨ).trans e₃.symm⟩

theorem K0.map_milnor_surjective : Function.Surjective (K0.map π) := by
  have key : ∀ Q : FGProj S, K0.cls Q ∈ (K0.map π).range := fun Q => by
    obtain ⟨P, ⟨e⟩⟩ := exists_patched H hu Q
    exact ⟨K0.cls P, (K0.map_cls π P).trans (K0.cls_congr e)⟩
  intro x
  obtain ⟨⟨a, b⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (V S))).surj x
  obtain ⟨⟨B⟩, _⟩ := b
  obtain ⟨A⟩ := a
  have h' : x + K0.cls B = K0.cls A := h
  rw [eq_sub_of_add_eq h']
  exact sub_mem (key A) (key B)

omit H hu in
/-- A class in `K₀` is `[P] - [Rᵐ]`. -/
theorem K0.exists_sub_free (x : K0 R) :
    ∃ (P : FGProj R) (m : ℕ), x = K0.cls P - K0.cls (FGProj.free R m) := by
  obtain ⟨⟨a, b⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (V R))).surj x
  obtain ⟨⟨B⟩, _⟩ := b
  obtain ⟨A⟩ := a
  have h' : x + K0.cls B = K0.cls A := h
  obtain ⟨m, C, ⟨e⟩⟩ := exists_complement B
  refine ⟨FGProj.sum R A C, m, ?_⟩
  have hm : K0.cls (FGProj.free R m) = K0.cls B + K0.cls C := by
    rw [← K0.cls_sum]
    exact K0.cls_congr e
  rw [K0.cls_sum, hm, ← h']
  abel

omit H hu in
theorem free_model {A B : Type u} [Ring A] [Ring B] (f : A →+* B) (a b m : ℕ) (P : FGProj A)
    (e : ((Ext f P.carrier × (Fin a → B)) × (Fin b → B)) ≃ₗ[B]
      ((Ext f (Fin m → A) × (Fin a → B)) × (Fin b → B))) :
    Nonempty (Ext f ((P.carrier × (Fin a → A)) × (Fin b → A)) ≃ₗ[B] (Fin (m + a + b) → B)) := by
  obtain ⟨ga⟩ := Ext.free f a
  obtain ⟨gb⟩ := Ext.free f b
  obtain ⟨gm⟩ := Ext.free f m
  exact ⟨(Ext.prod f _ _).trans <| (((Ext.prod f _ _).trans
    ((LinearEquiv.refl B _).prodCongr ga)).prodCongr gb).trans <| e.trans <|
    (((gm.prodCongr (LinearEquiv.refl B _)).trans (powAdd B m a)).prodCongr
      (LinearEquiv.refl B _)).trans (powAdd B (m + a) b)⟩

theorem K0.map_milnor_injective (hZ : Function.Injective (K0.map q)) :
    Function.Injective (K0.map π) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hx' : K0.map ε x = 0 := by
    apply hZ
    have h : p.comp π = q.comp ε := RingHom.ext H.comm
    rw [map_zero, ← AddMonoidHom.comp_apply, ← K0.map_comp, ← h, K0.map_comp,
      AddMonoidHom.comp_apply, hx, map_zero]
  obtain ⟨P, m, rfl⟩ := K0.exists_sub_free x
  rw [map_sub, sub_eq_zero, K0.map_cls, K0.map_cls] at hx hx'
  obtain ⟨a, ⟨ea⟩⟩ := K0.stable_of_cls_eq hx
  obtain ⟨b, ⟨eb⟩⟩ := K0.stable_of_cls_eq hx'
  obtain ⟨e⟩ := free_model π a b m P (ea.prodCongr (LinearEquiv.refl S _))
  obtain ⟨f⟩ := free_model ε a b m P ((prodSwapRight Z _ _ _).trans
    ((eb.prodCongr (LinearEquiv.refl Z _)).trans (prodSwapRight Z _ _ _)))
  let P' : FGProj R := FGProj.sum R (FGProj.sum R P (FGProj.free R a)) (FGProj.free R b)
  obtain ⟨g⟩ := free_of_free H hu P' e f
  have h : K0.cls P' = K0.cls (FGProj.sum R (FGProj.sum R (FGProj.free R m) (FGProj.free R a))
      (FGProj.free R b)) :=
    K0.cls_congr (g.trans (((powAdd R m a).prodCongr (LinearEquiv.refl R _)).trans
      (powAdd R (m + a) b)).symm)
  rw [K0.cls_sum, K0.cls_sum, K0.cls_sum, K0.cls_sum] at h
  exact sub_eq_zero.mpr (add_right_cancel (add_right_cancel h))

/-- **Patching theorem.** For a Milnor square over a field `k` whose units lift to `S`, with
`K₀(Z) → K₀(k)` injective, `π_* : K₀(R) → K₀(S)` is an isomorphism. -/
noncomputable def K0.milnorEquiv (hZ : Function.Injective (K0.map q)) : K0 R ≃+ K0 S :=
  AddEquiv.ofBijective (K0.map π) ⟨K0.map_milnor_injective H hu hZ, K0.map_milnor_surjective H hu⟩

theorem K0.milnorEquiv_apply (hZ : Function.Injective (K0.map q)) (x : K0 R) :
    K0.milnorEquiv H hu hZ x = K0.map π x := rfl

end Glue

end KTheoryLab
