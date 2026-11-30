import Seven257StopQuad
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s15 : S := (1664,[13,61,127,313,1087],31)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h15 : ¬possible s15 := by
  apply cut 15 0x29e980e0e6362887398283883888260a2268280 _ [] (by decide +kernel)
  simp

end Seed257Only17
