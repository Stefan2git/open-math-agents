import Seven257StopQuad
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s2 : S := (2144,[103,313,991,2143],32)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h2 : ¬possible s2 := by
  apply cut 12 0x3a4e83928298ca603882888828a28286820e4a4280 _ [] (by decide +kernel)
  simp

end Seed257Only17
