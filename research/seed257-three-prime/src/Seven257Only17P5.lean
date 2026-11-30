import Seven257StopQuad
import Seven257Only17P4
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s5 : S := (110282,[31,67,823,20023],31)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h5 : ¬possible s5 := by
  apply cut 16 0xa898a237830a3208288a0283880f82938228883820e3228828220 _ [s4] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h4

end Seed257Only17
