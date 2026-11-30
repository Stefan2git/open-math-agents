import Seven257StopQuad
import Seven257Only17P13
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s14 : S := (262112,[61,127,1087,1663,2503,131071,262111],76)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h14 : ¬possible s14 := by
  apply cut 15 0xb698ca62884e91e93a4c38dc2983788898290a639288dca313a40a40 _ [s13] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h13

end Seed257Only17
