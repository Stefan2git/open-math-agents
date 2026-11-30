import Seven257StopQuad
import Seven257Only17P22
import Seven257Only17P23
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s25 : S := (499712,[17,61,13183,40063,131071,262111],70)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h25 : ¬possible s25 := by
  apply cut 13 0x3e980e7962a78298c029f333380a288a00029b2838288200 _ [s23,s22] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h23,h22⟩

end Seed257Only17
