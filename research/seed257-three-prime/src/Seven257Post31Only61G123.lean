import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s369 : S := (499712,[61,103,6007,29023,131071,262111],71)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h369 : ¬Seed257Restricted.possible {37,61} s369 := by
  apply Seed257Restricted.cut {37,61} 16 0x3ce1ca62a0e776283838800a22a00a892c28ca8028a01e6382a0e0e20298e0e20a4ce03d0ca22320 _ [] (by decide +kernel)
  simp

def s370 : S := (210944,[61,6007,8191,29023,131071,210943],77)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h370 : ¬Seed257Restricted.possible {37,61} s370 := by
  apply Seed257Restricted.cut {37,61} 23 0x3a6320ca2890e0e21f8dcca203386888289cce0f0f929ce3370ce1ce1e48378a24383880a23280e080 _ [] (by decide +kernel)
  simp

def s371 : S := (29024,[61,103,907,6007,8191],44)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h371 : ¬Seed257Restricted.possible {37,61} s371 := by
  apply Seed257Restricted.cut {37,61} 13 0x389e26360a224ff2038ccc8c3ca2208e20a220a00f88c1a690 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
