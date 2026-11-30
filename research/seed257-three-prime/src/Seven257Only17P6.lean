import Seven257StopQuad
import Seven257Only17P5
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s6 : S := (20024,[31,67,823,20023],31)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h6 : ¬possible s6 := by
  apply cut 15 0xb83888389f3c398e6632a200e783c0e428288c8ca328824e3232000 _ [s5] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h5

end Seed257Only17
