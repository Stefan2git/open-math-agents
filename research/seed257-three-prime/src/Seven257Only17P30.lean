import Seven257StopQuad
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s30 : S := (262112,[17,79,127,823,15607,131071,262111],72)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h30 : ¬possible s30 := by
  apply cut 12 0x388b0a80a2838cce32c0a0a2a02800ac0a28a230280a28a2380282a8080 _ [] (by decide +kernel)
  simp

end Seed257Only17
