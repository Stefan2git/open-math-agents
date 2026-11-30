import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s156 : S := (4194272,[3,1663,37591,499711,1048447,1048573,1568767,4194271],125)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h156 : ¬Seed257Restricted.possible {37,61} s156 := by
  apply Seed257Restricted.cut {37,61} 16 0x3aa00e69a277320288a1cca20a22038da269e0f880a23280a64a60e480a278338838880a2640 _ [] (by decide +kernel)
  simp

def s157 : S := (1048574,[3,383,1663,37591,131071,499711,524287,1048447],107)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h157 : ¬Seed257Restricted.possible {37,61} s157 := by
  apply Seed257Restricted.cut {37,61} 15 0x299ca0e08ca1a60a630fa4c8288838388a20a06d29829880a23388a00e22883a00 _ [] (by decide +kernel)
  simp

def s158 : S := (1568768,[383,1663,37591,131071,499711,524287,786431,1048447],125)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h158 : ¬Seed257Restricted.possible {37,61} s158 := by
  apply Seed257Restricted.cut {37,61} 15 0x3cf0e939f98c0fa630f0e20c288c029e379e0b039c0fce1e0e03e0ca0e0a220390a40e88389298298c0 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
