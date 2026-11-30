import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s0 : S := (72,[13,19,61,71],16)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h0 : ¬Seed257Restricted.possible {37,61} s0 := by
  apply Seed257Restricted.cut {37,61} 18 0x289a79ca70a2b02a2880383892a4a80a8038028e0a880a1a2602980e323880e6283380a228280 _ [] (by decide +kernel)
  simp

def s1 : S := (190754,[127,751,1213,1663,8191,15607,24481],75)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h1 : ¬Seed257Restricted.possible {37,61} s1 := by
  apply Seed257Restricted.cut {37,61} 18 0x38cca670a67e02ca4e0e37330e281e40f8d8c298c699a4e0a20a21e40e287283808a620a6230e22280a20 _ [] (by decide +kernel)
  simp

def s2 : S := (3405824,[127,751,1213,1663,8191,24481,131071,499423,1048573],117)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h2 : ¬Seed257Restricted.possible {37,61} s2 := by
  apply Seed257Restricted.cut {37,61} 17 0x29a20f80a4a0e69a0e7e00a84e0ce00a790fdc3f70c338a038c0a2234a60e7282880e28c0 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
