import Seven257StopQuad
import Seven257Only17P3
import Seven257Only17P6
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s7 : S := (824,[31,67,313,823],25)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h7 : ¬possible s7 := by
  apply cut 15 0x28a0e08a72a00e6328a07a088a0a31e202898e8120e6982892200 _ [s3,s6] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h3,h6⟩

end Seed257Only17
