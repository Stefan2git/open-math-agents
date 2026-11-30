import Seven257StopQuad
import Seven257Only17P1
import Seven257Only17P2
import Seven257Only17P7
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s11 : S := (128,[31,67,79,103],20)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h11 : ¬possible s11 := by
  apply cut 19 0xf3a387e03880e880298828888389289a0a201e43888888a210a248 _ [s1,s2,s7] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h1,h2,h7⟩

end Seed257Only17
