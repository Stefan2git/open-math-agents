import Seven257StopQuad
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s13 : S := (1689608,[61,127,1087,1663,2503,131071,262111,1048573],96)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h13 : ¬possible s13 := by
  apply cut 13 0x298f8d398333780f86e2800e8280a23e0b02a01 _ [] (by decide +kernel)
  simp

end Seed257Only17
