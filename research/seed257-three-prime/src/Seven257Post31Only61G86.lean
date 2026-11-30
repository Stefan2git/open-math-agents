import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s258 : S := (463808,[13,47,127,487,16381,131071,463807],71)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h258 : ¬Seed257Restricted.possible {37,61} s258 := by
  apply Seed257Restricted.cut {37,61} 10 0x28a0dce28372869a3c0a2830a26280f38ce12c00a988f00 _ [] (by decide +kernel)
  simp

def s259 : S := (1048448,[13,47,127,7247,15583,131071,524287,1048447],95)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h259 : ¬Seed257Restricted.possible {37,61} s259 := by
  apply Seed257Restricted.cut {37,61} 16 0x399a982e028c6a4e89c2c2e0a82c0e804f2a03c2e60a0a28a8c2e002ac8013a8c403e803e80ac2c4a7a2000 _ [] (by decide +kernel)
  simp

def s260 : S := (524288,[13,47,127,7247,8191,15583,131071,524287],88)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h260 : ¬Seed257Restricted.possible {37,61} s260 := by
  apply Seed257Restricted.cut {37,61} 12 0xe338288c697a4a27a03a90398a60a80a28128a1a22880029e9c38c288c692cdde2000 _ [s259] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h259

end Seven257Post31Only61
