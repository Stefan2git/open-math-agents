import Seven257StopQuad
import Seven257Only17P20
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s27 : S := (13184,[17,61,103,313,8191],34)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h27 : ¬possible s27 := by
  apply cut 11 0xfa0289b8c4382886a60b9882900e26828a00 _ [s20] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h20

end Seed257Only17
