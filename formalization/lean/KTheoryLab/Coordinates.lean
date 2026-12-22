/-
K-Theory Research Lab — values of the isomorphisms for finite products of rings.

The isomorphisms of `Semisimple.lean` and `CyclicAlgebra.lean` are built from `V.piFin`; here
their coordinates are computed on every class, through the maps induced by the projections:
* `K0.ringEquiv_eq_map`: `K0.ringEquiv e` is the map induced by `e`;
* `K0.localProduct_apply`, `K0.cyclicAlgebra_apply`: the `i`-th coordinate is the rank after
  base change to the `i`-th local factor;
* `K0.piDivision_cls`: the `i`-th coordinate of `[P]` is the dimension of `Dᵢ ⊗ P`;
* `K0.semisimpleModel`, `K0.semisimpleModel_apply`: THM-011a for a given decomposition
  `A ≅ ∏ᵢ M_{dᵢ}(Dᵢ)`.
-/
import KTheoryLab.Functor
import KTheoryLab.CyclicAlgebra

universe u

namespace KTheoryLab

open Algebra (GrothendieckAddGroup)

section Maps

variable {R S T : Type u} [Ring R] [Ring S] [Ring T]

theorem V.map_comp_apply (f : R →+* S) (g : S →+* T) (x : V R) :
    V.map g (V.map f x) = V.map (g.comp f) x := by
  obtain ⟨P⟩ := x
  exact Quotient.sound ⟨Ext.comp f P.carrier g⟩

theorem V.ringEquiv_eq_map (e : R ≃+* S) (x : V R) :
    V.ringEquiv e x = V.map (e : R →+* S) x := by
  obtain ⟨P⟩ := x
  refine (Quotient.sound ⟨?_⟩ : V.mk (FGProj.ext (e : R →+* S) P) = V.mk (FGProj.transport e P)).symm
  exact Ext.equivOf (Transport.of e P.carrier)
    { toFun := fun x => Ext.ι (e : R →+* S) P.carrier x
      map_add' := fun x y => map_add (Ext.ι (e : R →+* S) P.carrier) x y
      map_smul' := fun s x => by
        have := (Ext.ι (e : R →+* S) P.carrier).map_smulₛₗ (e.symm s) x
        rw [show ((e : R →+* S) (e.symm s)) = s from e.apply_symm_apply s] at this
        exact this } (fun _ => rfl) (fun m => Ext.lift_ι _ _)

/-- `K0.ringEquiv e` is the induced map `e_*`. -/
theorem K0.ringEquiv_eq_map (e : R ≃+* S) (x : K0 R) :
    K0.ringEquiv e x = K0.map (e : R →+* S) x := by
  have h : (K0.ringEquiv e).toAddMonoidHom = K0.map (e : R →+* S) := by
    apply KTheoryLab.hom_ext
    intro v
    show grCongr (V.ringEquiv e) (GrothendieckAddGroup.of v) = grMap _ (GrothendieckAddGroup.of v)
    rw [grCongr_of, grMap_of, V.ringEquiv_eq_map]
  exact DFunLike.congr_fun h x

theorem V.prodEquiv_eq_map (x : V (R × S)) :
    V.prodEquiv R S x = (V.map (RingHom.fst R S) x, V.map (RingHom.snd R S) x) := by
  obtain ⟨P⟩ := x
  exact Prod.ext (Quotient.sound ⟨(Ext.fst R S P.carrier).symm⟩)
    (Quotient.sound ⟨(Ext.snd R S P.carrier).symm⟩)

/-- The components of `V(∏ᵢ Rᵢ) ≅ ∏ᵢ V(Rᵢ)` are induced by the projections. -/
theorem V.piFin_apply : ∀ {n : ℕ} (R : Fin n → Type u) [∀ i, Ring (R i)] (x : V (∀ i, R i))
    (i : Fin n), V.piFin R x i = V.map (Pi.evalRingHom R i) x
  | 0, _, _, _, i => i.elim0
  | n + 1, R, _, x, i => by
    have ih := V.piFin_apply fun i : Fin n => R i.succ
    simp only [V.piFin, AddEquiv.trans_apply, V.prodEquiv_eq_map, V.ringEquiv_eq_map,
      V.map_comp_apply]
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine (ih _ j).trans ?_
      rw [V.map_comp_apply]
      rfl

end Maps

section Values

variable {r : ℕ} {A : Type u} [Ring A]

/-- The `i`-th coordinate of `K0.localProduct` is the rank over the `i`-th local factor. -/
theorem K0.localProduct_apply (L : Fin r → Type u) [∀ i, Ring (L i)] [∀ i, IsLocalRing (L i)]
    (e : A ≃+* ∀ i, L i) (x : K0 A) (i : Fin r) :
    K0.localProduct L e x i =
      K0.equivIntLocalNC (L i) (K0.map ((Pi.evalRingHom L i).comp (e : A →+* ∀ i, L i)) x) := by
  have h : (Pi.evalAddMonoidHom (fun _ => ℤ) i).comp (K0.localProduct L e).toAddMonoidHom =
      (K0.equivIntLocalNC (L i)).toAddMonoidHom.comp
        (K0.map ((Pi.evalRingHom L i).comp (e : A →+* ∀ i, L i))) := by
    apply KTheoryLab.hom_ext
    intro v
    show grPiNatEquiv (V.localProduct L e) (GrothendieckAddGroup.of v) i =
      grothendieckEquivIntOfEquivNat (V.equivNatLocal (L i)) (grMap _ (GrothendieckAddGroup.of v))
    rw [grPiNatEquiv_of, grMap_of, grothendieckEquivIntOfEquivNat_of]
    show ((V.equivNatLocal (L i) (V.piFin L (V.ringEquiv e v) i) : ℕ) : ℤ) = _
    rw [V.piFin_apply, V.ringEquiv_eq_map, V.map_comp_apply]
  exact DFunLike.congr_fun h x

/-- THM-003 on every module: the `i`-th coordinate of `[P]` is `dim_{Dᵢ} (Dᵢ ⊗ P)`. -/
theorem K0.piDivision_cls (D : Fin r → Type u) [∀ i, DivisionRing (D i)]
    (P : FGProj (∀ i, D i)) (i : Fin r) :
    K0.piDivision D (K0.cls P) i =
      Module.finrank (D i) (Ext (Pi.evalRingHom D i) P.carrier) := by
  haveI := fun i => isLocalRing_of_divisionRing (D i)
  refine (K0.localProduct_apply D (RingEquiv.refl _) _ i).trans ?_
  show K0.equivIntLocalNC (D i) (K0.map (Pi.evalRingHom D i) (K0.cls P)) = _
  rw [K0.map_cls]
  exact K0.equivIntLocalNC_cls (D i) _ _
    (Module.finBasis (D i) (Ext (Pi.evalRingHom D i) P.carrier)).equivFun

/-- **THM-011a for a given decomposition** `A ≅ ∏ᵢ M_{dᵢ}(Dᵢ)`. -/
noncomputable def K0.semisimpleModel (D : Fin r → Type u) [∀ i, DivisionRing (D i)]
    (d : Fin r → ℕ) [∀ i, NeZero (d i)]
    (e : A ≃+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) : K0 A ≃+ (Fin r → ℤ) :=
  grPiNatEquiv ((V.ringEquiv e).trans (V.semisimpleModel D d))

/-- Its `i`-th coordinate is `K₀(A) → K₀(M_{dᵢ}(Dᵢ)) ≅ K₀(Dᵢ) ≅ ℤ` (projection, Morita,
dimension); so the column module `Dᵢ^{dᵢ}` of the `i`-th factor has `i`-th coordinate `1`. -/
theorem K0.semisimpleModel_apply (D : Fin r → Type u) [∀ i, DivisionRing (D i)]
    (d : Fin r → ℕ) [∀ i, NeZero (d i)]
    (e : A ≃+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) (x : K0 A) (i : Fin r) :
    K0.semisimpleModel D d e x i = K0.equivInt (D i) (K0.matrixEquiv (D i) (d i)
      (K0.map ((Pi.evalRingHom (fun i => Matrix (Fin (d i)) (Fin (d i)) (D i)) i).comp
        (e : A →+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i))) x)) := by
  have hsymm : ∀ v, K0.matrixEquiv (D i) (d i) (GrothendieckAddGroup.of v) =
      GrothendieckAddGroup.of ((V.matrixEquiv (D i) (d i)).symm v) := fun v => by
    rw [K0.matrixEquiv, AddEquiv.symm_apply_eq, grCongr_of, AddEquiv.apply_symm_apply]
  have h : (Pi.evalAddMonoidHom (fun _ => ℤ) i).comp (K0.semisimpleModel D d e).toAddMonoidHom =
      ((K0.equivInt (D i)).toAddMonoidHom.comp (K0.matrixEquiv (D i) (d i)).toAddMonoidHom).comp
        (K0.map ((Pi.evalRingHom (fun i => Matrix (Fin (d i)) (Fin (d i)) (D i)) i).comp
          (e : A →+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)))) := by
    apply KTheoryLab.hom_ext
    intro v
    show grPiNatEquiv ((V.ringEquiv e).trans (V.semisimpleModel D d))
        (GrothendieckAddGroup.of v) i =
      K0.equivInt (D i) (K0.matrixEquiv (D i) (d i) (grMap _ (GrothendieckAddGroup.of v)))
    rw [grPiNatEquiv_of, grMap_of, hsymm, K0.equivInt, grothendieckEquivIntOfEquivNat_of]
    show ((V.matrixNat (D i) (d i) (V.piFin _ (V.ringEquiv e v) i) : ℕ) : ℤ) = _
    rw [V.piFin_apply, V.ringEquiv_eq_map, V.map_comp_apply]
    rfl
  exact DFunLike.congr_fun h x

end Values

section Cyclic

open Polynomial UniqueFactorizationMonoid
open scoped Classical

/-- The generator of `Cₙ` goes to `X`. -/
theorem cyclicEquiv_gen (k : Type u) [CommRing k] (n : ℕ) [NeZero n] :
    cyclicEquiv k n (MonoidAlgebra.of k _ (cycGen n)) = AdjoinRoot.root (X ^ n - 1 : k[X]) := by
  show MonoidAlgebra.lift k _ _ (cycHom _ (root_pow_eq_one k n))
    (MonoidAlgebra.of k _ (cycGen n)) = _
  rw [MonoidAlgebra.lift_of, cycHom_gen]

variable {F : Type u} [Field F]

theorem K0.quotientPoly_regular {g : F[X]} (hg : g ≠ 0) :
    K0.quotientPoly hg (K0.cls (FGProj.regular _)) = 1 := K0.localProduct_regular _ _

theorem K0.quotientPoly_cone {g : F[X]} (hg : g ≠ 0) :
    Set.range (fun v : V (F[X] ⧸ Ideal.span {g}) =>
      K0.quotientPoly hg (GrothendieckAddGroup.of v)) = {x | ∀ i, 0 ≤ x i} :=
  K0.localProduct_cone _ _

/-- The `i`-th coordinate of `K0.cyclicAlgebra` is the rank after base change to the `i`-th local
factor `F[X]/(qᵉ)`. -/
theorem K0.cyclicAlgebra_apply (n : ℕ) [NeZero n] (x : K0 (CyclicAlgebra F n))
    (i : Fin (numFactors (X ^ n - 1 : F[X]))) :
    K0.cyclicAlgebra F n x i = K0.equivIntLocalNC _
      (K0.map ((Pi.evalRingHom _ i).comp (cyclicLocalProduct F n).toRingHom) x) :=
  K0.localProduct_apply _ _ x i

end Cyclic

end KTheoryLab
