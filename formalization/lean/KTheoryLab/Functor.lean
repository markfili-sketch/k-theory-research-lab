/-
K-Theory Research Lab — THM-005 for arbitrary rings: `K₀` is a functor.

All rings are in one universe. Mathlib's `TensorProduct` needs a commutative base. For a homomorphism `f : R →+* S` of
arbitrary rings we build `S ⊗_R P` by hand (`Ext f P`): the quotient of the `S`-module
`S ⊗_ℤ P` by the relations `s f(r) ⊗ p = s ⊗ r p`. It is used only through its universal
property: `Ext.lift`, `Ext.hom_ext` (`S`-linear maps `Ext f P → M` are `f`-semilinear maps
`P → M`).

* `K0.map f : K₀(R) →+ K₀(S)`, `[P] ↦ [S ⊗_R P]`, `[R] ↦ [S]`;
* `K0.map_id`, `K0.map_comp`: functoriality;
* `K0.prodEquiv_eq_map`: the components of `K0.prodEquiv` (THM-006) are induced by the
  two projections;
* `K0.map_algebraMap`: over a commutative base it agrees with `K0.baseChange`.
-/
import KTheoryLab.Split
import KTheoryLab.Product
import KTheoryLab.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Quotient.Basic

universe u

namespace KTheoryLab

open Algebra (GrothendieckAddGroup)
open TensorProduct

section Ext

variable {R S T : Type u} [Ring R] [Ring S] [Ring T] (f : R →+* S)
variable (P : Type u) [AddCommGroup P] [Module R P]

/-- The relations `s f(r) ⊗ p - s ⊗ r p`. -/
def Ext.rel : Submodule S (S ⊗[ℤ] P) :=
  Submodule.span S {x | ∃ (s : S) (r : R) (p : P), x = (s * f r) ⊗ₜ[ℤ] p - s ⊗ₜ[ℤ] (r • p)}

/-- `S ⊗_R P` for a homomorphism `f : R → S` of arbitrary rings. -/
def Ext : Type u := (S ⊗[ℤ] P) ⧸ Ext.rel f P

namespace Ext

instance : AddCommGroup (Ext f P) := inferInstanceAs (AddCommGroup ((S ⊗[ℤ] P) ⧸ Ext.rel f P))
instance : Module S (Ext f P) := inferInstanceAs (Module S ((S ⊗[ℤ] P) ⧸ Ext.rel f P))

/-- The quotient map. -/
def mkQ : (S ⊗[ℤ] P) →ₗ[S] Ext f P := (Ext.rel f P).mkQ

theorem mkQ_surjective : Function.Surjective (mkQ f P) := (Ext.rel f P).mkQ_surjective

theorem mkQ_rel (s : S) (r : R) (p : P) :
    mkQ f P ((s * f r) ⊗ₜ[ℤ] p) = mkQ f P (s ⊗ₜ[ℤ] (r • p)) := by
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨s, r, p, rfl⟩)

/-- `p ↦ 1 ⊗ p`. -/
def ι : P →ₛₗ[f] Ext f P where
  toFun p := mkQ f P (1 ⊗ₜ[ℤ] p)
  map_add' p q := by rw [TensorProduct.tmul_add, map_add]
  map_smul' r p := by
    rw [← mkQ_rel, one_mul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable {f P}
variable {M : Type u} [AddCommGroup M] [Module S M]

/-- Universal property, existence. -/
def lift (g : P →ₛₗ[f] M) : Ext f P →ₗ[S] M :=
  (Ext.rel f P).liftQ
    (AlgebraTensorModule.lift
      (LinearMap.toSpanSingleton S (P →ₗ[ℤ] M) g.toAddMonoidHom.toIntLinearMap)) (by
    rw [Ext.rel, Submodule.span_le]
    rintro _ ⟨s, r, p, rfl⟩
    show _ = _
    rw [map_sub, sub_eq_zero]
    show (s * f r) • g p = s • g (r • p)
    rw [g.map_smulₛₗ, mul_smul])

@[simp] theorem lift_ι (g : P →ₛₗ[f] M) (p : P) : lift g (ι f P p) = g p :=
  one_smul S (g p)

/-- Universal property, uniqueness. -/
theorem hom_ext {g h : Ext f P →ₗ[S] M} (H : ∀ p, g (ι f P p) = h (ι f P p)) : g = h := by
  ext x
  obtain ⟨y, rfl⟩ := mkQ_surjective f P x
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul s p =>
    have : mkQ f P (s ⊗ₜ[ℤ] p) = s • ι f P p := by
      show _ = s • mkQ f P (1 ⊗ₜ[ℤ] p)
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul, H]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- An `S`-linear equivalence from two maps inverse to each other on generators. -/
def equivOf (g : P →ₛₗ[f] M) (h : M →ₗ[S] Ext f P) (h1 : ∀ p, h (g p) = ι f P p)
    (h2 : ∀ m, lift g (h m) = m) : Ext f P ≃ₗ[S] M :=
  LinearEquiv.ofLinear (lift g) h (LinearMap.ext h2)
    (hom_ext fun p => by simp [h1])

variable {Q : Type u} [AddCommGroup Q] [Module R Q]

/-- `S ⊗_R -` on linear maps. -/
def map (h : P →ₗ[R] Q) : Ext f P →ₗ[S] Ext f Q := lift ((ι f Q).comp h)

@[simp] theorem map_ι (h : P →ₗ[R] Q) (p : P) : map (f := f) h (ι f P p) = ι f Q (h p) :=
  lift_ι _ p

/-- `S ⊗_R -` on isomorphisms. -/
def congr (e : P ≃ₗ[R] Q) : Ext f P ≃ₗ[S] Ext f Q :=
  LinearEquiv.ofLinear (map e.toLinearMap) (map e.symm.toLinearMap)
    (hom_ext fun p => by simp) (hom_ext fun p => by simp)

variable (f P Q)

/-- `S ⊗_R (P × Q) ≅ (S ⊗_R P) × (S ⊗_R Q)`. -/
def prod : Ext f (P × Q) ≃ₗ[S] Ext f P × Ext f Q :=
  LinearEquiv.ofLinear
    ((map (LinearMap.fst R P Q)).prod (map (LinearMap.snd R P Q)))
    ((map (LinearMap.inl R P Q)).coprod (map (LinearMap.inr R P Q)))
    (by
      refine LinearMap.prod_ext (hom_ext fun p => ?_) (hom_ext fun p => ?_) <;> simp)
    (hom_ext fun p => by simp [← map_add])

/-- `S ⊗_R R ≅ S`. -/
def regular : Ext f R ≃ₗ[S] S :=
  equivOf (f := f) (P := R)
    { toFun := fun r => f r
      map_add' := map_add f
      map_smul' := fun r x => map_mul f r x }
    (LinearMap.toSpanSingleton S _ (ι f R 1))
    (fun r => by
      show f r • ι f R 1 = ι f R r
      rw [← LinearMap.map_smulₛₗ, smul_eq_mul, mul_one])
    (fun s => by
      rw [LinearMap.toSpanSingleton_apply, map_smul, lift_ι]
      show s * f 1 = s
      rw [map_one, mul_one])

theorem subsingleton [Subsingleton P] : Subsingleton (Ext f P) := by
  have h : (LinearMap.id : Ext f P →ₗ[S] Ext f P) = 0 :=
    hom_ext fun p => by rw [Subsingleton.elim p 0]; simp
  exact ⟨fun a b => (DFunLike.congr_fun h a).trans (DFunLike.congr_fun h b).symm⟩

/-- `S ⊗_R Rⁿ ≅ Sⁿ`. -/
theorem free : ∀ n : ℕ, Nonempty (Ext f (Fin n → R) ≃ₗ[S] (Fin n → S))
  | 0 => by
    haveI := subsingleton f (Fin 0 → R)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  | n + 1 => by
    obtain ⟨e⟩ := free n
    exact ⟨(congr (Fin.consLinearEquiv R fun _ : Fin (n + 1) => R).symm).trans <|
      (prod f R (Fin n → R)).trans <| ((regular f).prodCongr e).trans
        (Fin.consLinearEquiv S fun _ : Fin (n + 1) => S)⟩

/-- `S ⊗_R P` is a summand of some `Sⁿ`. -/
theorem summand (P : FGProj R) : ∃ (n : ℕ) (Q : Type u) (_ : AddCommGroup Q) (_ : Module S Q),
    Nonempty ((Fin n → S) ≃ₗ[S] Ext f P.carrier × Q) := by
  obtain ⟨n, Q, ⟨e⟩⟩ := exists_complement P
  obtain ⟨g⟩ := free f n
  exact ⟨n, Ext f Q.carrier, inferInstance, inferInstance,
    ⟨g.symm.trans ((congr e).trans (prod f _ _))⟩⟩

instance finite (P : FGProj R) : Module.Finite S (Ext f P.carrier) := by
  obtain ⟨n, Q, _, _, ⟨e⟩⟩ := summand f P
  exact Module.Finite.of_surjective ((LinearMap.fst S _ _).comp e.toLinearMap)
    (Prod.fst_surjective.comp e.surjective)

instance projective (P : FGProj R) : Module.Projective S (Ext f P.carrier) := by
  obtain ⟨n, Q, _, _, ⟨e⟩⟩ := summand f P
  exact Module.Projective.of_split (e.symm.toLinearMap.comp (LinearMap.inl S _ _))
    ((LinearMap.fst S _ _).comp e.toLinearMap) (by ext x; simp)

end Ext

/-- `S ⊗_R P`, bundled. -/
def FGProj.ext (P : FGProj R) : FGProj S :=
  ⟨Ext f P.carrier, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- `V(R) →+ V(S)`, `⟨P⟩ ↦ ⟨S ⊗_R P⟩`. -/
def V.map : V R →+ V S where
  toFun := Quotient.lift (fun P => V.mk (FGProj.ext f P))
    (fun _ _ ⟨e⟩ => Quotient.sound ⟨Ext.congr e⟩)
  map_zero' := by
    haveI : Subsingleton (FGProj.ext f (FGProj.zero R)).carrier :=
      Ext.subsingleton f PUnit.{u + 1}
    exact Quotient.sound ⟨LinearEquiv.ofSubsingleton _ _⟩
  map_add' := by
    rintro ⟨P⟩ ⟨Q⟩
    exact Quotient.sound ⟨Ext.prod f P.carrier Q.carrier⟩

/-- **THM-005 (arbitrary rings).** `f_* : K₀(R) → K₀(S)`, `[P] ↦ [S ⊗_R P]`. -/
noncomputable def K0.map : K0 R →+ K0 S := grMap (V.map f)

theorem K0.map_cls (P : FGProj R) : K0.map f (K0.cls P) = K0.cls (FGProj.ext f P) := grMap_of _ _

theorem K0.map_regular : K0.map f (K0.cls (FGProj.regular R)) = K0.cls (FGProj.regular S) := by
  rw [K0.map_cls]
  exact K0.cls_congr (Ext.regular f)

/-- `(id_R)_* = id`. -/
theorem K0.map_id : K0.map (RingHom.id R) = AddMonoidHom.id (K0 R) := by
  apply KTheoryLab.hom_ext
  rintro ⟨P⟩
  show K0.map _ (K0.cls P) = K0.cls P
  rw [K0.map_cls]
  exact K0.cls_congr (Ext.equivOf (f := RingHom.id R) LinearMap.id
    (Ext.ι (RingHom.id R) P.carrier) (fun _ => rfl) (fun m => Ext.lift_ι _ m))

section Comp

variable (g : S →+* T)

/-- `T ⊗_S (S ⊗_R P) ≅ T ⊗_R P`. -/
def Ext.comp : Ext g (Ext f P) ≃ₗ[T] Ext (g.comp f) P :=
  letI : Module S (Ext (g.comp f) P) := Module.compHom _ g
  let a : Ext f P →ₗ[S] Ext (g.comp f) P := Ext.lift (f := f)
    { toFun := fun p => Ext.ι (g.comp f) P p
      map_add' := map_add _
      map_smul' := fun r p => (Ext.ι (g.comp f) P).map_smulₛₗ r p }
  let a' : Ext f P →ₛₗ[g] Ext (g.comp f) P :=
    { toFun := a, map_add' := map_add a, map_smul' := fun s x => map_smul a s x }
  let b : P →ₛₗ[g.comp f] Ext g (Ext f P) :=
    { toFun := fun p => Ext.ι g _ (Ext.ι f P p)
      map_add' := fun p q => by rw [map_add, map_add]
      map_smul' := fun r p => by rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]; rfl }
  have ha : ∀ p, a' (Ext.ι f P p) = Ext.ι (g.comp f) P p := fun p => Ext.lift_ι (f := f) _ p
  LinearEquiv.ofLinear (Ext.lift a') (Ext.lift b)
    (Ext.hom_ext fun p => by
      rw [LinearMap.comp_apply, Ext.lift_ι]
      show Ext.lift a' (Ext.ι g _ (Ext.ι f P p)) = _
      rw [Ext.lift_ι, ha]; rfl)
    (Ext.hom_ext fun x => by
      rw [LinearMap.comp_apply, Ext.lift_ι, LinearMap.id_apply]
      letI : Module S (Ext g (Ext f P)) := Module.compHom _ g
      let c : Ext f P →ₗ[S] Ext g (Ext f P) :=
        { toFun := fun x => Ext.lift b (a' x)
          map_add' := fun x y => by rw [map_add, map_add]
          map_smul' := fun s x => by rw [LinearMap.map_smulₛₗ, map_smul]; rfl }
      let c' : Ext f P →ₗ[S] Ext g (Ext f P) :=
        { toFun := fun x => Ext.ι g _ x
          map_add' := map_add _
          map_smul' := fun s x => LinearMap.map_smulₛₗ _ s x }
      have : c = c' := Ext.hom_ext fun p => by
        show Ext.lift b (a' (Ext.ι f P p)) = Ext.ι g _ (Ext.ι f P p)
        rw [ha, Ext.lift_ι]; rfl
      exact DFunLike.congr_fun this x)

/-- `(g ∘ f)_* = g_* ∘ f_*`. -/
theorem K0.map_comp : K0.map (g.comp f) = (K0.map g).comp (K0.map f) := by
  apply KTheoryLab.hom_ext
  rintro ⟨P⟩
  show K0.map _ (K0.cls P) = K0.map g (K0.map f (K0.cls P))
  rw [K0.map_cls, K0.map_cls, K0.map_cls]
  exact (K0.cls_congr (Ext.comp f P.carrier g)).symm

end Comp

end Ext

section Projections

variable (R S : Type u) [Ring R] [Ring S]

/-- `R ⊗_{R×S} M ≅ e₁M`. -/
def Ext.fst (M : Type u) [AddCommGroup M] [Module (R × S) M] :
    Ext (RingHom.fst R S) M ≃ₗ[R] part₁ R S M :=
  Ext.equivOf (proj₁ R S M)
    { toFun := fun x => Ext.ι _ M (x : M)
      map_add' := fun x y => map_add _ (x : M) y
      map_smul' := fun r x => (Ext.ι (RingHom.fst R S) M).map_smulₛₗ (r, 0) (x : M) }
    (fun x => by
      show Ext.ι _ M (((1 : R), (0 : S)) • x) = _
      rw [LinearMap.map_smulₛₗ]
      exact one_smul R _)
    (fun x => (Ext.lift_ι _ _).trans (proj₁_of_mem R S M x))

/-- `S ⊗_{R×S} M ≅ e₂M`. -/
def Ext.snd (M : Type u) [AddCommGroup M] [Module (R × S) M] :
    Ext (RingHom.snd R S) M ≃ₗ[S] part₂ R S M :=
  Ext.equivOf (proj₂ R S M)
    { toFun := fun x => Ext.ι _ M (x : M)
      map_add' := fun x y => map_add _ (x : M) y
      map_smul' := fun r x => (Ext.ι (RingHom.snd R S) M).map_smulₛₗ (0, r) (x : M) }
    (fun x => by
      show Ext.ι _ M (((0 : R), (1 : S)) • x) = _
      rw [LinearMap.map_smulₛₗ]
      exact one_smul S _)
    (fun x => (Ext.lift_ι _ _).trans (proj₂_of_mem R S M x))

/-- **THM-006, full statement.** The isomorphism `K₀(R × S) ≅ K₀(R) × K₀(S)` is induced by the
two projections. -/
theorem K0.prodEquiv_eq_map (x : K0 (R × S)) :
    K0.prodEquiv R S x = (K0.map (RingHom.fst R S) x, K0.map (RingHom.snd R S) x) := by
  have h : (K0.prodEquiv R S).toAddMonoidHom =
      (K0.map (RingHom.fst R S)).prod (K0.map (RingHom.snd R S)) := by
    apply KTheoryLab.hom_ext
    rintro ⟨P⟩
    show K0.prodEquiv R S (K0.cls P) = (K0.map _ (K0.cls P), K0.map _ (K0.cls P))
    rw [K0.prodEquiv_cls, K0.map_cls, K0.map_cls]
    exact Prod.ext (K0.cls_congr (Ext.fst R S P.carrier).symm)
      (K0.cls_congr (Ext.snd R S P.carrier).symm)
  exact DFunLike.congr_fun h x

end Projections

section Commutative

variable (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]

/-- Over a commutative base, `Ext (algebraMap R A) P` is Mathlib's `A ⊗[R] P`. -/
noncomputable def Ext.tensor (P : Type u) [AddCommGroup P] [Module R P] :
    Ext (algebraMap R A) P ≃ₗ[A] A ⊗[R] P :=
  letI : Module R (Ext (algebraMap R A) P) := Module.compHom _ (algebraMap R A)
  haveI : IsScalarTower R A (Ext (algebraMap R A) P) :=
    ⟨fun r a x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let ιR : P →ₗ[R] Ext (algebraMap R A) P :=
    { toFun := Ext.ι _ P
      map_add' := map_add _
      map_smul' := fun r p => LinearMap.map_smulₛₗ _ r p }
  let g : P →ₛₗ[algebraMap R A] A ⊗[R] P :=
    { toFun := fun p => 1 ⊗ₜ p
      map_add' := fun p q => TensorProduct.tmul_add _ _ _
      map_smul' := fun r p => by
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul] }
  let h : A ⊗[R] P →ₗ[A] Ext (algebraMap R A) P :=
    AlgebraTensorModule.lift (LinearMap.toSpanSingleton A (P →ₗ[R] Ext (algebraMap R A) P) ιR)
  Ext.equivOf g h (fun p => by
      show AlgebraTensorModule.lift _ ((1 : A) ⊗ₜ[R] p) = _
      rw [AlgebraTensorModule.lift_tmul]
      exact one_smul A (Ext.ι (algebraMap R A) P p)) (fun m => by
    have : (Ext.lift g).comp h = LinearMap.id := by
      refine AlgebraTensorModule.curry_injective (LinearMap.ext_ring (LinearMap.ext fun p => ?_))
      show Ext.lift g ((1 : A) • Ext.ι _ P p) = 1 ⊗ₜ p
      rw [one_smul, Ext.lift_ι]; rfl
    exact DFunLike.congr_fun this m)

/-- The construction agrees with `K0.baseChange` for an algebra over a commutative ring. -/
theorem K0.map_algebraMap : K0.map (algebraMap R A) = K0.baseChange R A := by
  apply KTheoryLab.hom_ext
  rintro ⟨P⟩
  show K0.map _ (K0.cls P) = K0.baseChange R A (K0.cls P)
  rw [K0.map_cls, K0.baseChange_cls]
  exact K0.cls_congr (Ext.tensor R A P.carrier)

end Commutative

end KTheoryLab
