import Seven257StopQuad
import Seven257Only17P9
import Seven257Only17P10
import Seven257Only17P11
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s12 : S := (68,[5,13,31,67],13)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h12 : ¬possible s12 := by
  apply cut 18 0xe9b288c80a22827872dc0298a312298838a00299a4a04e2e03c6220a20 _ [s11,s10,s9] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h11,h10,h9⟩

end Seed257Only17
