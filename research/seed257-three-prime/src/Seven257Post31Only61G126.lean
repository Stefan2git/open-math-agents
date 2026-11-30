import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s378 : S := (9662,[3,61,47,103,4831,8191],41)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h378 : ¬Seed257Restricted.possible {37,61} s378 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e20b288c299c8a62388f200388c8a222388b200ac032983c8ca32330a4e80a280a282800 _ [] (by decide +kernel)
  simp

def s379 : S := (154592,[61,47,103,8191,24571,131071,154591],76)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h379 : ¬Seed257Restricted.possible {37,61} s379 := by
  apply Seed257Restricted.cut {37,61} 13 0x39f2880f398ce20380f98c8388c2838c80e23328822880e223838280e2282388388c28288a280a00 _ [] (by decide +kernel)
  simp

def s380 : S := (131072,[47,4831,8191,24571,50263,131071],74)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h380 : ¬Seed257Restricted.possible {37,61} s380 := by
  apply Seed257Restricted.cut {37,61} 11 0x299e20ce62228988398cca68c32980e3038ccce20e220a10 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
