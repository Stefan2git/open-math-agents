import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s141 : S := (154592,[13,127,751,1951,4831,8191,24571],67)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h141 : ¬Seed257Restricted.possible {37,61} s141 := by
  apply Seed257Restricted.cut {37,61} 15 0x3a60a82886933e228386929cc380e288cc0a10a893a2284e038b3330f880d2a7a80ca2300b4a60ce220a240 _ [] (by decide +kernel)
  simp

def s142 : S := (851864,[13,127,751,1951,4831,8191,131071,786271],89)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h142 : ¬Seed257Restricted.possible {37,61} s142 := by
  apply Seed257Restricted.cut {37,61} 15 0x28e0ce8284ff00aa81ec0a2b1a4e0388a221e2f00b029a780ac0a84b2831e227a200e28a00a283a0000ee04 _ [] (by decide +kernel)
  simp

def s143 : S := (2930402,[13,127,751,1951,4831,8191,24571,131071,524287],103)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h143 : ¬Seed257Restricted.possible {37,61} s143 := by
  apply Seed257Restricted.cut {37,61} 13 0x298a638e2800fa802ac02a810a82c292880e378e82800e3693b00e82a028c0a638b0288e8028e0a300 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
