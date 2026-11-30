import Seven257StopQuad
import Seven257Only17P21
import Seven257Only17P24
import Seven257Only17P25
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s26 : S := (31232,[17,61,313,8191,13183],41)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h26 : ¬possible s26 := by
  apply cut 14 0xe828a3284fa200fe30f02d003a0a78383880a27080a2888a02a01c _ [s21,s25,s24] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h21,h25,h24⟩

end Seed257Only17
