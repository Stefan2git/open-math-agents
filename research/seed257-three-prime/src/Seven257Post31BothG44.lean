import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s132 : S := (131072,[3,13,383,1951,8191,9397,131071],64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h132 : ¬Seed257Restricted.possible {37,61} s132 := by
  apply Seed257Restricted.cut {37,61} 14 0x2898e788e0a0a21e4e083a20938888398a269820a2224a22320e328b82a00283b80c2c92b08a820c00 _ [] (by decide +kernel)
  simp

def s133 : S := (786432,[13,1951,8191,9397,98047,131071,524287,786431],109)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h133 : ¬Seed257Restricted.possible {37,61} s133 := by
  apply Seed257Restricted.cut {37,61} 16 0x3a780a24a278ca60a630e30e331e3338788e0e0e21a40a84b3790a67929802889ce0a30a203980 _ [] (by decide +kernel)
  simp

def s134 : S := (524288,[3,13,1951,8191,9397,98047,131071,524287],91)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h134 : ¬Seed257Restricted.possible {37,61} s134 := by
  apply Seed257Restricted.cut {37,61} 14 0xa226398328a2e01e24e70e370e028a0a0a21a4a236938cca2a028a803a0b02a0ca0028a28c02a80a8000 _ [s133] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h133

end Seven257Post31Both
