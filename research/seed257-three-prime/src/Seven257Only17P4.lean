import Seven257StopQuad
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s4 : S := (253952,[67,823,131071,160183,253951],64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h4 : ¬possible s4 := by
  apply cut 12 0x38a18e3288a1ca334a33328830a221e240 _ [] (by decide +kernel)
  simp

end Seed257Only17
