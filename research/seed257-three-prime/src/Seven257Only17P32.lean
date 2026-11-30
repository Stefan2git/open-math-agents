import Seven257StopQuad
import Seven257Only17P29
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s32 : S := (15608,[17,79,127,823,1951,8191],47)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h32 : ¬possible s32 := by
  apply cut 18 0xa628387838ce3722e34e4ca0330a42a04e38828980f28222898280a680 _ [s29] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h29

end Seed257Only17
