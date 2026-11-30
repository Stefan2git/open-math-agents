import Seven257StopQuad
/-! Excluding 31 forces the least remaining prime above 31 in the 19-only residual. -/
namespace Seed257No31
open CapacityFrontier
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem closed : ¬CapacityStopQuad.possible (32,[3,3,13,19],7) := by
  have h : Closed (CapacityStopQuad.advance 3) (32,[3,3,13,19],7) := by
    apply certify 20 _ [] (by decide +kernel)
    simp
  exact h _ (CapacityStopQuad.laws 3)
#print axioms closed
end Seed257No31