import Seven257StopQuad
import Seven257Only17P14
import Seven257Only17P15
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s16 : S := (884,[13,17,61,127,313],25)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h16 : ¬possible s16 := by
  apply cut 16 0x389e628a0c3c382288a0a080a320e262880e40a263288a00 _ [s15,s14] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h15,h14⟩

end Seed257Only17
