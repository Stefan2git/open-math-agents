import Seven257StopQuad
import Seven257Only17P19
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s28 : S := (314,[17,61,103,157],20)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h28 : ¬possible s28 := by
  apply cut 17 0xe89e384a608eca2088808a03828a0860a62280 _ [s19] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h19

end Seed257Only17
