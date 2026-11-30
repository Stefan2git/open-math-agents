import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s243 : S := (13184,[61,103,887,6143,8191],44)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h243 : ¬Seed257Restricted.possible {37,61} s243 := by
  apply Seed257Restricted.cut {37,61} 14 0x298a608ce83c2883890e2879cca208e21a4a12a20e4a2263700a6380a262828ca0280 _ [] (by decide +kernel)
  simp

def s244 : S := (4944,[61,887,4943],24)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h244 : ¬Seed257Restricted.possible {37,61} s244 := by
  apply Seed257Restricted.cut {37,61} 20 0x3e0a323398208cce83879a7a4a83928ce8284300f98ce0e0c0fe89803e4a0a20a438882ccc08328380a2208 _ [] (by decide +kernel)
  simp

def s245 : S := (210944,[3,61,3547,8191,131071,210943],63)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h245 : ¬Seed257Restricted.possible {37,61} s245 := by
  apply Seed257Restricted.cut {37,61} 12 0x29a67393820e98298a203e60f29828c0a029e20e2270a73939838a00a0e28c300a22388a2208a200 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
