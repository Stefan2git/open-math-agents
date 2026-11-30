import Seven257StopQuad
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s33 : S := (8192,[17,79,127,823,1951],34)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h33 : ¬possible s33 := by
  apply cut 16 0x2a28e084b320b830a60a4e232820e1a58ca30 _ [] (by decide +kernel)
  simp

end Seed257Only17
