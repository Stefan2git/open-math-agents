import Seven257StopQuad
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s10 : S := (824,[31,67,103,127,631],30)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h10 : ¬possible s10 := by
  apply cut 19 0x2898ce363383821f0e9829a80c298a0298338c8393720a0e3821a4e4 _ [] (by decide +kernel)
  simp

end Seed257Only17
