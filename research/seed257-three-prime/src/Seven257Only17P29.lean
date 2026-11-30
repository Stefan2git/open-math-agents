import Seven257StopQuad
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s29 : S := (895424,[17,823,1951,16381,80263,131071,524287],87)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h29 : ¬possible s29 := by
  apply cut 14 0x39e280e333879cb8393930cca2600e338690a7e039289838c388380 _ [] (by decide +kernel)
  simp

end Seed257Only17
