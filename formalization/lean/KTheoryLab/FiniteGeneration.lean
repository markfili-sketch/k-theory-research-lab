/-
K-Theory Research Lab — THM-030, LEM-011: three ways in which `K₁` fails to be finitely generated,
and the criterion for a finite group plus a divisible one.

Bass's conjecture says that `Kₙ(R)` is finitely generated when `R` is a *regular* ring, finitely
generated over `ℤ`. Here `S[ε]` is finitely generated over `ℤ` and not reduced, so not regular
(`dual_not_isRegularRing` in `KTheoryLab.Regular`),
and by THM-029 `K₁(S[ε])` contains the additive group of `S` as a direct factor:

* `S = ℤ[X]`: a direct sum of infinitely many copies of `ℤ` (infinite rank);
* `S = (ℤ/p)[X]`: a direct sum of infinitely many copies of `ℤ/p` (infinite torsion);
* `S = ℤ[1/2]`: a copy of `ℤ[1/2]`, in which every element is divisible by every power of `2`
  (`zHalf_two_divisible`). That it has rank one and no torsion is a remark, not stated in Lean.

`fg_prod_divisible_iff` (LEM-011): for `F` finite and `D` torsion-free and divisible, `F × D` is
finitely generated iff `D` is zero, while `F × D` and `F` have the same quotient by every `m ≥ 1`
(`divisible_mem_range`). The conjecture itself is neither proved nor tested here.
-/
import KTheoryLab.DualNumbers
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.CharP.Algebra

universe u

namespace KTheoryLab

open TrivSqZeroExt
open scoped DualNumber Polynomial

section Criterion

/-- A finitely generated torsion-free group in which every element is divisible by `2` is zero. -/
theorem subsingleton_of_fg_of_divisible (D : Type u) [AddCommGroup D] [HasUniqueDiv D]
    (hdiv : ∀ d : D, ∃ e : D, 2 • e = d) (hfg : AddGroup.FG D) : Subsingleton D := by
  have : Module.Finite ℤ D := Module.Finite.iff_addGroup_fg.2 hfg
  have : Module.Free ℤ D := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ D
  by_contra hD
  rw [not_subsingleton_iff_nontrivial] at hD
  obtain ⟨i⟩ : Nonempty (Module.Free.ChooseBasisIndex ℤ D) := b.index_nonempty
  obtain ⟨e, he⟩ := hdiv (b i)
  have h := congrArg (fun d => b.repr d i) he
  simp only [map_nsmul, smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    nsmul_eq_mul] at h
  omega

/-- **LEM-011.** For `F` finite and `D` torsion-free and divisible, `F × D` is finitely generated
iff `D = 0`. -/
theorem fg_prod_divisible_iff (F D : Type u) [AddCommGroup F] [Finite F] [AddCommGroup D]
    [HasUniqueDiv D] (hdiv : ∀ m : ℕ, m ≠ 0 → ∀ d : D, ∃ e : D, m • e = d) :
    AddGroup.FG (F × D) ↔ Subsingleton D := by
  constructor
  · intro h
    exact subsingleton_of_fg_of_divisible D (hdiv 2 two_ne_zero)
      (AddGroup.fg_of_surjective (f := AddMonoidHom.snd F D) Prod.snd_surjective)
  · intro h
    have : Finite (F × D) := inferInstance
    infer_instance

/-- The reductions modulo `m` do not see `D`: `(f, d)` is a multiple of `m` in `F × D` iff `f` is
one in `F`. -/
theorem divisible_mem_range (F D : Type u) [AddCommGroup F] [AddCommGroup D]
    (hdiv : ∀ m : ℕ, m ≠ 0 → ∀ d : D, ∃ e : D, m • e = d) (m : ℕ) (hm : m ≠ 0) (f : F) (d : D) :
    (∃ x : F × D, m • x = (f, d)) ↔ ∃ y : F, m • y = f := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.1, congrArg Prod.fst hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨e, he⟩ := hdiv m hm d
    exact ⟨(y, e), Prod.ext hy he⟩

end Criterion

noncomputable section

section General

variable (S : Type u) [CommRing S]

/-- If `K₁(S[ε])` is finitely generated, so is the additive group of `S`. -/
theorem addGroup_fg_of_K1_dual (h : Group.FG (K1 S[ε])) : AddGroup.FG S := by
  rw [AddGroup.fg_iff_mul_fg]
  exact Group.fg_of_surjective (f := (MonoidHom.snd _ _).comp (K1.dualEquiv S).toMonoidHom)
    (Prod.snd_surjective.comp (K1.dualEquiv S).surjective)

/-- `S[ε]` is finitely generated over `ℤ` if `S` is. -/
theorem dual_finiteType [Algebra.FiniteType ℤ S] : Algebra.FiniteType ℤ S[ε] := by
  have h1 : Algebra.FiniteType S S[ε] := by
    refine ⟨⟨{DualNumber.eps}, ?_⟩⟩
    rw [Finset.coe_singleton, eq_top_iff]
    intro x _
    have hx : x = algebraMap S S[ε] (fst x) + (snd x) • DualNumber.eps := by
      ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
    rw [hx]
    exact add_mem (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin rfl) _)
  exact Algebra.FiniteType.trans (S := S) inferInstance h1

/-- `S[X]` is finitely generated over `ℤ` if `S` is. -/
theorem polynomial_finiteType [Algebra.FiniteType ℤ S] : Algebra.FiniteType ℤ S[X] := by
  have h1 : Algebra.FiniteType S S[X] := inferInstance
  exact Algebra.FiniteType.trans (S := S) inferInstance h1

/-- `S[ε]` is not reduced (hence not regular) if `S ≠ 0`. -/
theorem dual_not_isReduced [Nontrivial S] : ¬ IsReduced S[ε] := by
  intro h
  have : (DualNumber.eps : S[ε]) = 0 :=
    h.eq_zero _ ⟨2, by rw [pow_two]; exact DualNumber.eps_mul_eps⟩
  have h1 := congrArg snd this
  simp at h1

/-- The additive group of `S` inside `K₁(S[ε])`, `s ↦ [1 + s ε]`. -/
def K1.tangent : S →+ Additive (K1 S[ε]) :=
  MonoidHom.toAdditiveRight ((K1.ofUnits S[ε]).comp dualUnit)

theorem K1.tangent_injective : Function.Injective (K1.tangent S) := by
  intro s t h
  have h' := congrArg (fun x => dlog (K1.det S[ε] (Additive.toMul x))) h
  have e : ∀ s : S, dlog (K1.det S[ε] (Additive.toMul (K1.tangent S s))) =
      Multiplicative.ofAdd s := fun s => by
    show dlog (K1.det S[ε] (K1.ofUnits S[ε] (dualUnit (Multiplicative.ofAdd s)))) = _
    rw [K1.det_ofUnits, dlog_dualUnit]
  simp only [e] at h'
  exact Multiplicative.ofAdd.injective h'

/-- For `S ≠ 0`, `K₁(S[X][ε])` contains `⨁_ℕ S`. -/
theorem K1.exists_finsupp : ∃ f : (ℕ →₀ S) →+ Additive (K1 S[X][ε]), Function.Injective f :=
  ⟨(K1.tangent S[X]).comp (Polynomial.basisMonomials S).repr.symm.toAddEquiv.toAddMonoidHom,
    (K1.tangent_injective _).comp (Polynomial.basisMonomials S).repr.symm.injective⟩

/-- The additive group of `S[X]` is not finitely generated. -/
theorem polynomial_not_fg [Nontrivial S] : ¬ AddGroup.FG S[X] := by
  intro h
  have h1 : Module.Finite ℤ S[X] := Module.Finite.iff_addGroup_fg.2 h
  exact Polynomial.not_finite (R := S) (Module.Finite.of_restrictScalars_finite ℤ S S[X])

end General

section Examples

/-- `ℤ[1/2]`. -/
abbrev ZHalf : Type := Localization.Away (2 : ℤ)

/-- **THM-030 (a).** Infinite rank: `K₁(ℤ[X][ε])` contains `⨁_ℕ ℤ` and is not finitely
generated. -/
theorem bass_rank :
    Algebra.FiniteType ℤ ℤ[X][ε] ∧ ¬ IsReduced ℤ[X][ε] ∧ ¬ Group.FG (K1 ℤ[X][ε]) ∧
      ∃ f : (ℕ →₀ ℤ) →+ Additive (K1 ℤ[X][ε]), Function.Injective f := by
  have h : Algebra.FiniteType ℤ ℤ[X][ε] :=
    @dual_finiteType ℤ[X] _ (polynomial_finiteType ℤ)
  exact ⟨h, dual_not_isReduced _,
    fun h => polynomial_not_fg ℤ (addGroup_fg_of_K1_dual _ h), K1.exists_finsupp ℤ⟩

/-- **THM-030 (b).** Infinite torsion: `K₁((ℤ/p)[X][ε])` contains `⨁_ℕ ℤ/p` and is not finitely
generated. -/
theorem bass_torsion (p : ℕ) [hp : Fact p.Prime] :
    Algebra.FiniteType ℤ (ZMod p)[X][ε] ∧ ¬ IsReduced (ZMod p)[X][ε] ∧
      ¬ Group.FG (K1 (ZMod p)[X][ε]) ∧
      ∃ f : (ℕ →₀ ZMod p) →+ Additive (K1 (ZMod p)[X][ε]), Function.Injective f := by
  have : Algebra.FiniteType ℤ (ZMod p) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId ℤ (ZMod p)) (ZMod.ringHom_surjective _)
  have h : Algebra.FiniteType ℤ (ZMod p)[X][ε] :=
    @dual_finiteType (ZMod p)[X] _ (polynomial_finiteType _)
  exact ⟨h, dual_not_isReduced _,
    fun h => polynomial_not_fg (ZMod p) (addGroup_fg_of_K1_dual _ h), K1.exists_finsupp _⟩

theorem zHalf_injective : Function.Injective (algebraMap ℤ ZHalf) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero)

/-- The additive group of `ℤ[1/2]` is not finitely generated. -/
theorem zHalf_not_fg : ¬ AddGroup.FG ZHalf := by
  intro h
  have : IsDomain ZHalf := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero)
  have : CharZero ZHalf := charZero_of_injective_algebraMap zHalf_injective
  obtain ⟨y, hy⟩ := (IsLocalization.Away.algebraMap_isUnit (S := ZHalf) (2 : ℤ)).exists_right_inv
  have hD := subsingleton_of_fg_of_divisible ZHalf (fun d => ⟨y * d, by
    have h2 : (2 : ZHalf) * y = 1 := by simpa using hy
    rw [nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, h2, one_mul]⟩) h
  exact not_subsingleton ZHalf hD

/-- Every element of `ℤ[1/2]` is divisible by every power of `2`. -/
theorem zHalf_two_divisible (n : ℕ) (x : ZHalf) : ∃ y : ZHalf, 2 ^ n • y = x := by
  obtain ⟨z, hz⟩ := (IsLocalization.Away.algebraMap_isUnit (S := ZHalf) (2 : ℤ)).exists_right_inv
  have h2 : (2 : ZHalf) * z = 1 := by simpa using hz
  refine ⟨z ^ n * x, ?_⟩
  rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow, h2, one_pow, one_mul]

/-- **THM-030 (c).** Unbounded denominators: `K₁(ℤ[1/2][ε])` contains a copy of the additive group
`ℤ[1/2]` and is not finitely generated. See `zHalf_two_divisible` for the denominators. -/
theorem bass_denominators :
    Algebra.FiniteType ℤ ZHalf[ε] ∧ ¬ IsReduced ZHalf[ε] ∧ ¬ Group.FG (K1 ZHalf[ε]) ∧
      ∃ f : ZHalf →+ Additive (K1 ZHalf[ε]), Function.Injective f := by
  have : Nontrivial ZHalf := zHalf_injective.nontrivial
  have h : @Algebra.FiniteType ℤ ZHalf _ _ (Ring.toIntAlgebra _) := by
    convert IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (2 : ℤ)) ZHalf
    exact Subsingleton.elim _ _
  exact ⟨dual_finiteType ZHalf, dual_not_isReduced _,
    fun h => zHalf_not_fg (addGroup_fg_of_K1_dual _ h), _, K1.tangent_injective _⟩

end Examples

end

end KTheoryLab
