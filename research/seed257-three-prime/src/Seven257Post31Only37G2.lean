import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s6 : S := (7874,[31,37,127,191,823,1531],41)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h6 : ¬Seed257Restricted.possible {37,61} s6 := by
  apply Seed257Restricted.cut {37,61} 14 0x3f80fe0b03284e60a78238830e22283224e2691e6328838a028ce06890e20 _ [] (by decide +kernel)
  simp

def s7 : S := (974432,[37,823,1531,126943,131071,388111,524287],93)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h7 : ¬Seed257Restricted.possible {37,61} s7 := by
  apply Seed257Restricted.cut {37,61} 13 0x38da262a1a4a4a68938029e60e300a9ce12289e7c0a27038a1298298838288a0e0e00 _ [] (by decide +kernel)
  simp

def s8 : S := (776222,[37,823,1531,126943,131071,524287,776221],94)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h8 : ¬Seed257Restricted.possible {37,61} s8 := by
  apply Seed257Restricted.cut {37,61} 14 0x38de370e0f83298381a79ca039829e30cce680f338693878c280e280690e6282873869a6830a30a3281c0 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
