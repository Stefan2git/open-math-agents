import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s156 : S := (253952,[191,8191,18541,79823,131071,253951],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h156 : ¬Seed257Restricted.possible {37,61} s156 := by
  apply Seed257Restricted.cut {37,61} 16 0x38f8380ce78de0ca61f323698a4e038932980a2303e30e2698332838c80e233038da70a220a24380 _ [] (by decide +kernel)
  simp

def s157 : S := (1270532,[3,8191,18541,63487,131071,1048573,1270531],98)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h157 : ¬Seed257Restricted.possible {37,61} s157 := by
  apply Seed257Restricted.cut {37,61} 12 0x29a73380cf4a838a06929a5a6029a00a69a33203f0fc2e200a8c2a204338f8c038b80a00 _ [] (by decide +kernel)
  simp

def s158 : S := (2373248,[3,191,1663,63487,131071,524287,2096893,2373247],110)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h158 : ¬Seed257Restricted.possible {37,61} s158 := by
  apply Seed257Restricted.cut {37,61} 17 0x39a63e0e64a6282020e9a3e00388f883a20b3e0f8343aaa00028a2803800a3e00ea02c00 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
