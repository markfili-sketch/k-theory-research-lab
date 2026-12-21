/-
K-Theory Research Lab — L1: functoriality of the Grothendieck completion.

* `GrothendieckAddGroup.map`-style maps `grMap f : G(M) →+ G(N)` induced by `f : M →+ N`;
* transport of an additive equivalence `grCongr : M ≃+ N → G(M) ≃+ G(N)`;
* products: `grProdEquiv : G(M × N) ≃+ G(M) × G(N)`.
Each map is pinned down by its value on generators `of m`.
-/
import KTheoryLab.Basic

namespace KTheoryLab

open Algebra

variable {M N P : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]

/-- The map of completions induced by an additive map. -/
noncomputable def grMap (f : M →+ N) : GrothendieckAddGroup M →+ GrothendieckAddGroup N :=
  GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp f)

@[simp] theorem grMap_of (f : M →+ N) (m : M) :
    grMap f (GrothendieckAddGroup.of m) = GrothendieckAddGroup.of (f m) := by
  rw [grMap, lift_of]
  rfl

theorem grMap_id : grMap (AddMonoidHom.id M) = AddMonoidHom.id _ :=
  hom_ext fun m => by rw [grMap_of]; rfl

theorem grMap_comp (g : N →+ P) (f : M →+ N) : grMap (g.comp f) = (grMap g).comp (grMap f) :=
  hom_ext fun m => by rw [AddMonoidHom.comp_apply, grMap_of, grMap_of, grMap_of]; rfl

/-- Transport of an additive equivalence to the completions. -/
noncomputable def grCongr (e : M ≃+ N) : GrothendieckAddGroup M ≃+ GrothendieckAddGroup N :=
  AddMonoidHom.toAddEquiv (grMap e.toAddMonoidHom) (grMap e.symm.toAddMonoidHom)
    (hom_ext fun m => by
      rw [AddMonoidHom.comp_apply, grMap_of, grMap_of]
      simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]; rfl)
    (hom_ext fun m => by
      rw [AddMonoidHom.comp_apply, grMap_of, grMap_of]
      simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]; rfl)

@[simp] theorem grCongr_of (e : M ≃+ N) (m : M) :
    grCongr e (GrothendieckAddGroup.of m) = GrothendieckAddGroup.of (e m) :=
  grMap_of _ m

/-- `G(M × N) → G(M) × G(N)`. -/
noncomputable def grProdHom : GrothendieckAddGroup (M × N) →+
    GrothendieckAddGroup M × GrothendieckAddGroup N :=
  (grMap (AddMonoidHom.fst M N)).prod (grMap (AddMonoidHom.snd M N))

/-- `G(M) × G(N) → G(M × N)`. -/
noncomputable def grProdInv : GrothendieckAddGroup M × GrothendieckAddGroup N →+
    GrothendieckAddGroup (M × N) :=
  (grMap (AddMonoidHom.inl M N)).coprod (grMap (AddMonoidHom.inr M N))

theorem grProdHom_of (x : M × N) :
    grProdHom (GrothendieckAddGroup.of x) =
      (GrothendieckAddGroup.of x.1, GrothendieckAddGroup.of x.2) := by
  simp only [grProdHom, AddMonoidHom.prod_apply, grMap_of]; rfl

theorem grProdInv_comp_inl :
    (grProdHom.comp grProdInv).comp (AddMonoidHom.inl (GrothendieckAddGroup M)
      (GrothendieckAddGroup N)) = AddMonoidHom.inl _ _ :=
  hom_ext fun m => by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.inl_apply, grProdInv,
      AddMonoidHom.coprod_apply, map_zero, add_zero, grMap_of, grProdHom_of]

theorem grProdInv_comp_inr :
    (grProdHom.comp grProdInv).comp (AddMonoidHom.inr (GrothendieckAddGroup M)
      (GrothendieckAddGroup N)) = AddMonoidHom.inr _ _ :=
  hom_ext fun m => by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.inr_apply, grProdInv,
      AddMonoidHom.coprod_apply, map_zero, zero_add, grMap_of, grProdHom_of]

/-- **L1 (products).** `G(M × N) ≃+ G(M) × G(N)`, `of (m, n) ↦ (of m, of n)`. -/
noncomputable def grProdEquiv : GrothendieckAddGroup (M × N) ≃+
    GrothendieckAddGroup M × GrothendieckAddGroup N :=
  AddMonoidHom.toAddEquiv grProdHom grProdInv
    (hom_ext (M := M × N) fun x => by
      obtain ⟨m, n⟩ := x
      rw [AddMonoidHom.comp_apply, grProdHom_of]
      simp only [grProdInv, AddMonoidHom.coprod_apply, grMap_of, AddMonoidHom.inl_apply,
        AddMonoidHom.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
      rfl)
    (by
      ext ⟨x, y⟩
      · have h1 := DFunLike.congr_fun (grProdInv_comp_inl (M := M) (N := N)) x
        have h2 := DFunLike.congr_fun (grProdInv_comp_inr (M := M) (N := N)) y
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.inl_apply,
          AddMonoidHom.inr_apply] at h1 h2
        have : (x, y) = (x, 0) + (0, y) := by simp
        rw [AddMonoidHom.comp_apply, this, map_add, map_add, h1, h2]
        simp
      · have h1 := DFunLike.congr_fun (grProdInv_comp_inl (M := M) (N := N)) x
        have h2 := DFunLike.congr_fun (grProdInv_comp_inr (M := M) (N := N)) y
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.inl_apply,
          AddMonoidHom.inr_apply] at h1 h2
        have : (x, y) = (x, 0) + (0, y) := by simp
        rw [AddMonoidHom.comp_apply, this, map_add, map_add, h1, h2]
        simp)

@[simp] theorem grProdEquiv_of (x : M × N) :
    grProdEquiv (GrothendieckAddGroup.of x) =
      (GrothendieckAddGroup.of x.1, GrothendieckAddGroup.of x.2) :=
  grProdHom_of x

end KTheoryLab
