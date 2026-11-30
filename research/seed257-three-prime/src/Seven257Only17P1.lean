import Seven257StopQuad
import Seven257Only17P0
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s1 : S := (7928,[67,103,991,2503],30)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h1 : ¬possible s1 := by
  apply cut 17 0xe68889a0388a138e0a4fa08a02898a0a0330e22230289a4282880e0 _ [s0] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h0

end Seed257Only17
