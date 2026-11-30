import Seven257StopQuad
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s3 : S := (34304,[67,313,823,3967,16381],46)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h3 : ¬possible s3 := by
  apply cut 12 0x29a0a789ca61a2240ba02898293a88398298a6700e24a438ce10 _ [] (by decide +kernel)
  simp

end Seed257Only17
