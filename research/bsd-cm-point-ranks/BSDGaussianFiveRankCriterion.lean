import BSDGaussianAnalyticOrder
import BSDCMResults

namespace BSDGaussianGlobal
open BSDCMReduction

/-- For the parameter-five curve over the fourth cyclotomic field, an upper
bound of one for the rational analytic order suffices for the weak BSD bound. -/
theorem gaussian_five_rank_criterion [DecidableEq (CyclotomicField 4 ℚ)]
    (L G : ℂ → ℂ)
    (hq : Meromorphic L ∧ ∀ z : ℂ, 3/2 < z.re → L z = (five ℚ).LSeries z)
    (hg : Meromorphic G ∧ ∀ z : ℂ, 3/2 < z.re → G z = (five (CyclotomicField 4 ℚ)).LSeries z)
    (h : meromorphicOrderAt L 1 ≤ 1) :
    meromorphicOrderAt G 1 ≤
      (Module.finrank ℤ (five (CyclotomicField 4 ℚ)).toAffine.Point : WithTop ℤ) := by
  let K := CyclotomicField 4 ℚ
  let _ : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  let _ : IsCyclotomicExtension {4} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
  have id : (ShortDyadic.curve (-25) 0).baseChange K = five K := by
    ext <;> simp [ShortDyadic.curve, WeierstrassCurve.baseChange, WeierstrassCurve.map, five]
  have rank : 2 ≤ Module.finrank ℤ (five K).toAffine.Point := by
    rw [← id]
    exact BSDComplexMultiplication.gaussian_rank_five
  rw [order_double K L G hq hg 1]
  obtain ⟨m,hm⟩ := WithTop.ne_top_iff_exists.mp (lt_top_iff_ne_top.mp (lt_of_le_of_lt h (by simp)))
  rw [← hm] at h ⊢
  have le : m ≤ 1 := by exact_mod_cast h
  have twice : (2 : ℤ)*m ≤ 2 := by omega
  have bound : (2 : ℤ)*m ≤ (Module.finrank ℤ (five K).toAffine.Point : ℤ) :=
    twice.trans (by exact_mod_cast rank)
  rw [show (2 : WithTop ℤ) = ((2 : ℤ) : WithTop ℤ) by norm_num, ← WithTop.coe_mul]
  exact_mod_cast bound

#print axioms gaussian_five_rank_criterion
end BSDGaussianGlobal