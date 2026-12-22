/-
K-Theory Research Lab — K₀ of a ring (DEF-002, DEF-004) and THM-001 in Lean.

`V R` is the monoid of isomorphism classes of finitely generated projective
left `R`-modules whose carrier lives in the same universe as `R`, under `×`
(direct sum). `K0 R` is its Grothendieck group. For a division ring `D`
(in particular a field) we prove `K0 D ≃+ ℤ`, with `[D] ↦ 1`.

Universe convention: carriers in `Type u` where `R : Type u`. Every f.g.
projective module is isomorphic to a summand of `Fin n → R : Type u`, so no
isomorphism class is lost (this remark is mathematical, not formalized).
-/
import KTheoryLab.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

universe u

namespace KTheoryLab

open Algebra (GrothendieckAddGroup)
open Module (finrank)

variable (R : Type u) [Ring R]

/-- A bundled finitely generated projective left `R`-module (DEF-001). -/
structure FGProj where
  carrier : Type u
  addCommGroup : AddCommGroup carrier
  module : Module R carrier
  finite : Module.Finite R carrier
  projective : Module.Projective R carrier

attribute [instance] FGProj.addCommGroup FGProj.module FGProj.finite FGProj.projective

namespace FGProj

/-- Isomorphism of modules as a setoid. -/
instance isoSetoid : Setoid (FGProj R) where
  r P Q := Nonempty (P.carrier ≃ₗ[R] Q.carrier)
  iseqv := ⟨fun _ => ⟨LinearEquiv.refl R _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Direct sum. -/
def sum (P Q : FGProj R) : FGProj R := ⟨P.carrier × Q.carrier, inferInstance, inferInstance, inferInstance, inferInstance⟩

instance : Module.Projective R PUnit.{u + 1} := Module.Projective.of_free

/-- The zero module. -/
def zero : FGProj R := ⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance, inferInstance⟩

instance : Unique (zero R).carrier := inferInstanceAs (Unique PUnit.{u + 1})

/-- The module `R` itself (the regular module). -/
def regular : FGProj R := ⟨R, inferInstance, inferInstance, inferInstance, inferInstance⟩

end FGProj

/-- DEF-002: the monoid `V(R)` of isomorphism classes of f.g. projective modules. -/
def V : Type (u + 1) := Quotient (FGProj.isoSetoid R)

namespace V

variable {R}

/-- The class `⟨P⟩` of a module. -/
def mk (P : FGProj R) : V R := Quotient.mk _ P

theorem mk_eq_mk {P Q : FGProj R} : mk P = mk Q ↔ Nonempty (P.carrier ≃ₗ[R] Q.carrier) :=
  Quotient.eq

instance : Add (V R) where
  add := Quotient.map₂ (FGProj.sum R) (fun _ _ ⟨e⟩ _ _ ⟨f⟩ => ⟨e.prodCongr f⟩)

instance : Zero (V R) := ⟨mk (FGProj.zero R)⟩

theorem mk_add_mk (P Q : FGProj R) : mk P + mk Q = mk (FGProj.sum R P Q) := rfl

instance : AddCommMonoid (V R) where
  add_assoc := by
    rintro ⟨P⟩ ⟨Q⟩ ⟨S⟩
    exact Quotient.sound ⟨LinearEquiv.prodAssoc R P.carrier Q.carrier S.carrier⟩
  zero_add := by
    rintro ⟨P⟩
    exact Quotient.sound ⟨LinearEquiv.uniqueProd⟩
  add_zero := by
    rintro ⟨P⟩
    exact Quotient.sound ⟨LinearEquiv.prodUnique⟩
  add_comm := by
    rintro ⟨P⟩ ⟨Q⟩
    exact Quotient.sound ⟨LinearEquiv.prodComm R P.carrier Q.carrier⟩
  nsmul := nsmulRec

end V

/-- DEF-004: `K₀(R)` is the Grothendieck group of `V(R)`. -/
abbrev K0 : Type (u + 1) := GrothendieckAddGroup (V R)

/-- The class `[P] ∈ K₀(R)`. -/
def K0.cls {R : Type u} [Ring R] (P : FGProj R) : K0 R := GrothendieckAddGroup.of (V.mk P)

theorem K0.cls_zero {R : Type u} [Ring R] : K0.cls (FGProj.zero R) = 0 :=
  map_zero GrothendieckAddGroup.of

theorem K0.cls_congr {R : Type u} [Ring R] {P Q : FGProj R} (e : P.carrier ≃ₗ[R] Q.carrier) :
    K0.cls P = K0.cls Q :=
  congrArg GrothendieckAddGroup.of (Quotient.sound ⟨e⟩)

section DivisionRing

variable (D : Type u) [DivisionRing D]

/-- The dimension map `V(D) → ℕ` (Step 1 of THM-001). -/
noncomputable def V.dim : V D →+ ℕ where
  toFun := Quotient.lift (fun P : FGProj D => finrank D P.carrier) (fun _ _ ⟨e⟩ => e.finrank_eq)
  map_zero' := Module.finrank_zero_of_subsingleton
  map_add' := by
    rintro ⟨P⟩ ⟨Q⟩
    exact Module.finrank_prod

theorem V.dim_mk (P : FGProj D) : V.dim D (V.mk P) = finrank D P.carrier := rfl

/-- Step 2 of THM-001: `dim : V(D) → ℕ` is bijective. -/
theorem V.dim_bijective : Function.Bijective (V.dim D) := by
  constructor
  · rintro ⟨P⟩ ⟨Q⟩ h
    exact Quotient.sound (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq h)
  · intro n
    refine ⟨V.mk ⟨Fin n → D, inferInstance, inferInstance, inferInstance, inferInstance⟩, ?_⟩
    rw [V.dim_mk]
    exact Module.finrank_fin_fun D

/-- `V(D) ≃+ ℕ`. -/
noncomputable def V.dimEquiv : V D ≃+ ℕ :=
  AddEquiv.ofBijective (V.dim D) (V.dim_bijective D)

/-- **THM-001** (for division rings, hence fields): `K₀(D) ≃+ ℤ`. -/
noncomputable def K0.equivInt : K0 D ≃+ ℤ :=
  grothendieckEquivIntOfEquivNat (V.dimEquiv D)

/-- The isomorphism sends `[P]` to `dim P`. -/
theorem K0.equivInt_cls (P : FGProj D) : K0.equivInt D (K0.cls P) = (finrank D P.carrier : ℤ) :=
  grothendieckEquivIntOfEquivNat_of _ _

/-- The class of `D` maps to `1`; hence `[D]` generates `K₀(D)`. -/
theorem K0.equivInt_regular : K0.equivInt D (K0.cls (FGProj.regular D)) = 1 := by
  rw [K0.equivInt_cls]
  exact_mod_cast Module.finrank_self D

end DivisionRing

end KTheoryLab
