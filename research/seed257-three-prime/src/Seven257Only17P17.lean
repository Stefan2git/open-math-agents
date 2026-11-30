import Seven257StopQuad
import Seven257Only17P16
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s17 : S := (314,[13,17,61,127,313],25)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h17 : ¬possible s17 := by
  apply cut 11 0xa6292a0a280b82280a6383829a0e0e20a82a002a002a24b30e24a2600 _ [s16] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h16

end Seed257Only17
