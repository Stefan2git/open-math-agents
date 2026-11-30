import Seven257StopQuad
import Seven257Only17P12
import Seven257Only17P36
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s37 : S := (20,[5,13,17],6)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h37 : ¬possible s37 := by
  apply cut 20 0x2889ca6320a220a1a24e0e0a0a088a0a00e4 _ [s12,s36] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h12,h36⟩

theorem excluded : ¬possible (20,[5,13,17],6) := h37
#print axioms excluded
end Seed257Only17
