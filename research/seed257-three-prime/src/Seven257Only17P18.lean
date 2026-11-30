import Seven257StopQuad
import Seven257Only17P17
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s18 : S := (128,[13,17,61,79,127],23)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h18 : ¬possible s18 := by
  apply cut 17 0xa28a02d283f80e338ce0033cc83939833887388a06a20a800a63288280 _ [s17] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h17

end Seed257Only17
