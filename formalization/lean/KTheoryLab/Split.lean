/-
K-Theory Research Lab — splitting lemmas used in several files.

* `splitOff`: a linear map with a section splits off its target;
* `exists_complement`: a f.g. projective module is a summand of `Rⁿ`;
* `K0.stable_of_cls_eq`: `[P] = [Q]` implies `P ⊕ Rⁿ ≅ Q ⊕ Rⁿ` (LEM-001, the nontrivial half).
-/
import KTheoryLab.K0
import KTheoryLab.Completion

universe u

namespace KTheoryLab

open Algebra (GrothendieckAddGroup)

variable {R : Type u} [Ring R]

/-- If `p : A → C` has a section `s`, then `A ≅ C × ker p`. -/
def splitOff {A C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C]
    (p : A →ₗ[R] C) (s : C →ₗ[R] A) (h : ∀ r, p (s r) = r) :
    A ≃ₗ[R] C × LinearMap.ker p where
  toFun a := (p a, ⟨a - s (p a), by rw [LinearMap.mem_ker, map_sub, h, sub_self]⟩)
  invFun x := s x.1 + (x.2 : A)
  map_add' a b := by
    refine Prod.ext (map_add p a b) (Subtype.ext ?_)
    simp only [map_add, Prod.snd_add, Submodule.coe_add]
    abel
  map_smul' r a := by
    refine Prod.ext (map_smul p r a) (Subtype.ext ?_)
    simp [smul_sub]
  left_inv a := by simp
  right_inv x := by
    obtain ⟨r, k, hk⟩ := x
    rw [LinearMap.mem_ker] at hk
    refine Prod.ext ?_ (Subtype.ext ?_) <;> simp [h, hk]

/-- A f.g. projective module is a direct summand of `Rⁿ`, with f.g. projective complement. -/
theorem exists_complement (P : FGProj R) :
    ∃ (n : ℕ) (Q : FGProj R), Nonempty ((Fin n → R) ≃ₗ[R] P.carrier × Q.carrier) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R P.carrier
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  let e := splitOff f s fun x => DFunLike.congr_fun hs x
  have : Module.Finite R (LinearMap.ker f) :=
    Module.Finite.of_surjective ((LinearMap.snd R _ _).comp e.toLinearMap)
      (Prod.snd_surjective.comp e.surjective)
  have : Module.Projective R (LinearMap.ker f) :=
    Module.Projective.of_split (e.symm.toLinearMap.comp (LinearMap.inr R _ _))
      ((LinearMap.snd R _ _).comp e.toLinearMap) (by ext x; simp)
  exact ⟨n, ⟨LinearMap.ker f, inferInstance, inferInstance, inferInstance, inferInstance⟩, ⟨e⟩⟩

/-- **LEM-001 (⇒).** `[P] = [Q]` in `K₀(R)` gives `P ⊕ Rⁿ ≅ Q ⊕ Rⁿ` for some `n`. -/
theorem K0.stable_of_cls_eq {P Q : FGProj R} (h : K0.cls P = K0.cls Q) :
    ∃ n : ℕ, Nonempty ((P.carrier × (Fin n → R)) ≃ₗ[R] Q.carrier × (Fin n → R)) := by
  have h' : AddLocalization.addMonoidOf (⊤ : AddSubmonoid (V R)) (V.mk P) =
      AddLocalization.addMonoidOf (⊤ : AddSubmonoid (V R)) (V.mk Q) := h
  obtain ⟨c, hc⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (V R))).eq_iff_exists.mp h'
  obtain ⟨⟨K⟩, _⟩ := c
  obtain ⟨e⟩ := Quotient.exact hc
  obtain ⟨n, K', ⟨f⟩⟩ := exists_complement K
  change (K.carrier × P.carrier) ≃ₗ[R] K.carrier × Q.carrier at e
  have key : ∀ X : FGProj R, Nonempty
      ((X.carrier × (Fin n → R)) ≃ₗ[R] (K.carrier × X.carrier) × K'.carrier) := fun X =>
    ⟨((LinearEquiv.refl R X.carrier).prodCongr f).trans <|
      (LinearEquiv.prodAssoc R X.carrier K.carrier K'.carrier).symm.trans <|
        (LinearEquiv.prodComm R X.carrier K.carrier).prodCongr (LinearEquiv.refl R K'.carrier)⟩
  obtain ⟨a⟩ := key P
  obtain ⟨b⟩ := key Q
  exact ⟨n, ⟨a.trans ((e.prodCongr (LinearEquiv.refl R _)).trans b.symm)⟩⟩

end KTheoryLab
