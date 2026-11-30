import Seven257StopQuad
import Seven257Only17P8
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s9 : S := (524288,[127,631,7933,16381,110281,131071,524287],92)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h9 : ¬possible s9 := by
  apply cut 14 0xe3ce0e21a24e380338de0a27e63028e1da360a280398a0a300293892980 _ [s8] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h8

end Seed257Only17
