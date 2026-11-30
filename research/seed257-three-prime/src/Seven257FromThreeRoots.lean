import Seven257Post31Realize
/-! Closing the three explicitly specified search roots suffices for the 19-only child. -/
open Finset
namespace Seed257Post31Split
def remaining : Prop :=
  ∀ R : Finset ℕ, R ⊆ range (2^128+1) →
    (∀ q ∈ R, q.Prime ∧ 3 < q ∧ q ∉ oldBanned) →
    (∏q∈R,ordCompl[2](q+1)) ∣ 2223*∏q∈R,q →
    (571311/524288:ℚ)*(1-1/2^90) ≤ ∏q∈R,(1+1/(q:ℚ)) →
    (∏q∈R,(1+1/(q:ℚ))) < (571311/524288:ℚ) → False

theorem from_roots
    (a : ¬Seed257Restricted.possible {37,61} (32,[3, 3, 13, 31, 37],13))
    (b : ¬Seed257Restricted.possible {37,61} (32,[3, 3, 13, 19, 61],13))
    (c : ¬Seed257Restricted.possible {37,61} (32,[3, 3, 13, 37, 61],14))
    : remaining := by
  intro R bounded hp hc lo hi
  apply split bounded hp hc lo hi
  · exact residual_of_closed [3, 3, 13, 31, 37] 13 134199 (34489143/33554432:ℚ) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) a
  · exact residual_of_closed [3, 3, 13, 19, 61] 13 135603 (34849971/33554432:ℚ) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) b
  · exact residual_of_closed [3, 3, 13, 37, 61] 14 264069 (67865733/67108864:ℚ) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) c
end Seed257Post31Split
#print axioms Seed257Post31Split.from_roots
