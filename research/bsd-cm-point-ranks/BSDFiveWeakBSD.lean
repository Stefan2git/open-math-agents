import FormalConjectures.Millennium.BSD
import BSDFiveExactRank

/-! Two instances of the pinned Formal Conjectures statement, proved using the
analytic continuations constructed from the actual elliptic Euler factors. -/

namespace BSDFive
open BSDCMReduction WeierstrassCurve.Affine.NumberField

theorem weakBSD_over_rationals : WeakBSD (five ℚ).toAffine := by
  have continuation : HasseWeil.HasMeromorphicContinuation (five ℚ) rationalContinuation :=
    ⟨fun s => (rational_entire.analyticAt s).meromorphicAt,fun _ hs => rational_agrees hs⟩
  exact ⟨rationalContinuation,continuation,rational_order_eq_rank _ continuation⟩

theorem weakBSD_over_gaussian_rationals (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    [IsCyclotomicExtension {4} ℚ K] : WeakBSD (five K).toAffine := by
  have continuation : HasseWeil.HasMeromorphicContinuation (five K) gaussianContinuation :=
    ⟨fun s => (gaussian_entire.analyticAt s).meromorphicAt,fun _ hs => gaussian_agrees K hs⟩
  exact ⟨gaussianContinuation,continuation,gaussian_order_eq_rank K _ continuation⟩

#print axioms weakBSD_over_rationals
#print axioms weakBSD_over_gaussian_rationals
end BSDFive