/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The general 2-torsion count and the descent index argument are adapted from
EllipticCurves/SelmerGroup.lean at commit 99bab8a2b5c442dd24284f56cf106705fa6327f9.
The index formula and Mordell–Weil theorem use the Stoll/mathlib backport by @nijv.
-/
import BSDFiveSplitDescent

namespace BSDFiveDescent
open WeierstrassCurve WeierstrassCurve.Affine Polynomial BSDCMReduction

section
variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)
  [W.IsElliptic] [W.IsCharNeTwoNF]

lemma two_nsmul_some_eq_zero {x : K} (hx : W.f.eval x = 0) :
    (2 : ℕ) • (Point.some _ _ (W.nonsingular_of_eval_f_eq_zero hx) : W.Point) = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
  refine ⟨rfl, ?_⟩
  simp

lemma y_eq_zero_of_two_nsmul_eq_zero {x y : K} (h : W.Nonsingular x y)
    (h2 : (2 : ℕ) • (Point.some _ _ h : W.Point) = 0) :
    y = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq] at h2
  have hy : 2 * y = 0 := by simp at h2; linear_combination h2
  exact (mul_eq_zero.mp hy).resolve_left W.two_ne_zero

lemma two_nsmul_eq_zero_iff {P : W.Point} :
    (2 : ℕ) • P = 0 ↔ P = 0 ∨ ∃ (x : K) (hx : W.f.eval x = 0),
      P = Point.some _ _ (W.nonsingular_of_eval_f_eq_zero hx) := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · cases P with
    | zero => exact .inl rfl
    | some x y h =>
      obtain rfl := y_eq_zero_of_two_nsmul_eq_zero W h hP
      exact .inr ⟨x, by simpa using (W.equation_iff_eval_f_eq_sq x 0).mp h.1, rfl⟩
  · rintro (rfl | ⟨x, hx, rfl⟩)
    exacts [smul_zero _, two_nsmul_some_eq_zero W hx]

/-- The `2`-torsion of the group of points consists of the origin and the points `(x, 0)`
at the roots of `f`. -/
theorem card_ker_nsmul_two :
    Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker =
      Nat.card {x : K // W.f.eval x = 0} + 1 := by
  have : Finite {x : K // W.f.eval x = 0} := (finite_setOfPred_isRoot W.f_ne_zero).to_subtype
  set g : Option {x : K // W.f.eval x = 0} → W.Point :=
    fun o ↦ o.elim 0 fun x ↦ Point.some _ _ (W.nonsingular_of_eval_f_eq_zero x.prop)
  have hg : g.Injective := Option.injective_iff.mpr
    ⟨fun a b h ↦ Subtype.ext (Point.some.inj h).1, fun ⟨x, hx⟩ ↦ Point.some_ne_zero _ hx⟩
  have hker : ((nsmulAddMonoidHom (α := W.Point) 2).ker : Set W.Point) = Set.range g := by
    ext P
    simp [two_nsmul_eq_zero_iff, Option.exists, g, eq_comm (b := P)]
  exact congr(Nat.card ↥$hker).trans <| (Nat.card_range_of_injective hg).trans Finite.card_option
end

theorem card_two : Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker = 4 := by
  rw [card_ker_nsmul_two E]
  let roots : Finset ℚ := {0,5,-5}
  have roots_eq : {x : ℚ | E.f.eval x = 0} = ↑roots := by
    ext x
    have cubic : E.f.eval x = x*(x-5)*(x+5) := by rw [eval_f]; change x^3+0*x^2+(-25)*x+0=_; ring
    change E.f.eval x=0 ↔ x ∈ roots
    rw [cubic]
    simp [roots,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,or_assoc]
  change Nat.card ↥{x : ℚ | E.f.eval x = 0} + 1 = 4
  rw [roots_eq]
  change Nat.card ↥roots + 1 = 4
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  decide

/-- The rational Mordell–Weil rank of the parameter-five congruent-number curve. -/
theorem rational_rank : Module.finrank ℤ E.Point = 1 := by
  let _ : AddGroup.FG E.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  have card : Nat.card E.μ.range =
      2 ^ Module.finrank ℤ E.Point * Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange E.μ).toEquiv, ker_μ_eq,
      ← Subgroup.index_eq_card,AddSubgroup.index_toSubgroup,AddSubgroup.index_range_nsmul_of_fg _ two_ne_zero]
  have lim := card_mu_le
  rw [card,card_two] at lim
  have lower := ShortDyadic.rank_five ℚ
  rw [BSDFive.base_curve_eq ℚ] at lower
  change 1 ≤ Module.finrank ℤ E.Point at lower
  apply le_antisymm _ lower
  by_contra! bad
  change 1 < Module.finrank ℤ E.Point at bad
  have powle := Nat.pow_le_pow_right (by decide : 0<2) (show 2 ≤ Module.finrank ℤ E.Point by omega)
  norm_num at powle
  omega

#print axioms card_two
#print axioms rational_rank
end BSDFiveDescent

namespace BSDFive
open BSDCMReduction

theorem gaussian_rank (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    [IsCyclotomicExtension {4} ℚ K] : Module.finrank ℤ (five K).toAffine.Point = 2 := by
  rw [gaussian_rank_double K,BSDFiveDescent.rational_rank]

theorem rational_order_eq_rank (L : ℂ → ℂ)
    (hL : Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = (five ℚ).LSeries s) :
    meromorphicOrderAt L 1 = (Module.finrank ℤ (five ℚ).toAffine.Point : WithTop ℤ) := by
  rw [rational_order L hL,BSDFiveDescent.rational_rank]
  rfl

theorem gaussian_order_eq_rank (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    [IsCyclotomicExtension {4} ℚ K] (G : ℂ → ℂ)
    (hG : Meromorphic G ∧ ∀ s : ℂ, 3/2 < s.re → G s = (five K).LSeries s) :
    meromorphicOrderAt G 1 = (Module.finrank ℤ (five K).toAffine.Point : WithTop ℤ) := by
  rw [gaussian_order K G hG,gaussian_rank K]
  rfl

#print axioms gaussian_rank
#print axioms rational_order_eq_rank
#print axioms gaussian_order_eq_rank
end BSDFive