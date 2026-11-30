import Seven257StopQuad
import Seven257Only17P30
import Seven257Only17P31
import Seven257Only17P32
import Seven257Only17P33
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s34 : S := (632,[17,61,79,103,127],26)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h34 : ¬possible s34 := by
  apply cut 15 0x2a0a6838ce18e60a37002ac0a0a820288800ca228828a2038630 _ [s33,s32,s30,s31] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h33,h32,h30,h31⟩

end Seed257Only17
