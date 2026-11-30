import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s198 : S := (195072,[37,383,1663,8191,31231,195071],66)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h198 : ¬Seed257Restricted.possible {37,61} s198 := by
  apply Seed257Restricted.cut {37,61} 13 0x2ca8288280e881a2ca42a0a3380a1a25a36b1c28e1a4e1c398c0a6632803a204 _ [] (by decide +kernel)
  simp

def s199 : S := (3405824,[3,37,127,383,31231,131071,1048447,3405823],92)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h199 : ¬Seed257Restricted.possible {37,61} s199 := by
  apply Seed257Restricted.cut {37,61} 16 0x28cb2a82c00a82697ce82a1a2ac0aaab0000000a6e90a802282e6298ca00a281ac9aca0000 _ [] (by decide +kernel)
  simp

def s200 : S := (54493184,[3,37,127,1663,31231,131071,2096893,25100287],98)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h200 : ¬Seed257Restricted.possible {37,61} s200 := by
  apply Seed257Restricted.cut {37,61} 18 0x3ba4a029e28869e28c690a33833298398e0e383a6b00aac00baa8002aaa00000002aa80aaaa000000 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
