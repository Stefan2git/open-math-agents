import Seven257StopQuad
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s0 : S := (210944,[103,991,16381,20023,34303,131071],73)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h0 : ¬possible s0 := by
  apply cut 12 0x39fc0f8e332803e0f2828800f83a630a30f28038ca1a8339800e34a20 _ [] (by decide +kernel)
  simp

end Seed257Only17
