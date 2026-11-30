import Seven257StopQuad
import Seven257Only17P26
import Seven257Only17P27
import Seven257Only17P28
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s35 : S := (128,[17,61,79,103],19)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h35 : ¬possible s35 := by
  apply cut 14 0xa3788a029e0a80a388a0280aa2028402880e32822698288398a0a02880 _ [s28,s27,s26] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h28,h27,h26⟩

end Seed257Only17
