import Seven257StopQuad
import Seven257Only17P18
import Seven257Only17P34
import Seven257Only17P35
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s36 : S := (62,[5,13,17,61],12)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h36 : ¬possible s36 := by
  apply cut 12 0xa22689e02d39a4689a6038e28280fa0c0a10e62828282028898c0 _ [s18,s35,s34] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h18,h35,h34⟩

end Seed257Only17
