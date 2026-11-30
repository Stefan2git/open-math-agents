import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s381 : S := (183488,[61,47,103,4831,8191,49141],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h381 : ¬Seed257Restricted.possible {37,61} s381 := by
  apply Seed257Restricted.cut {37,61} 14 0x38dca730a69338c280e78e30a20389a243a4a0e03828cce080e2323880a78d8c332383888388ca23028a00 _ [] (by decide +kernel)
  simp

def s382 : S := (309824,[61,47,103,8191,49141,154591],60)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h382 : ¬Seed257Restricted.possible {37,61} s382 := by
  apply Seed257Restricted.cut {37,61} 12 0x2de8980e9de4e02880a6898328880f838c2838c828880a2220e32883388382888a20a0a20280 _ [] (by decide +kernel)
  simp

def s383 : S := (524222,[61,47,103,49141,154591,524221],66)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h383 : ¬Seed257Restricted.possible {37,61} s383 := by
  apply Seed257Restricted.cut {37,61} 11 0x3889ec39e0a200a2e828e00b8a00288bc2a000a23382a201a87a0b0289c2a0ca0a628200 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
