import Seven257StopQuad
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s20 : S := (21284,[17,61,103,313,16381],35)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h20 : ¬possible s20 := by
  apply cut 13 0x289fa602929898a202cca28a0a04392289280 _ [] (by decide +kernel)
  simp

end Seed257Only17
