import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s381 : S := (1015424,[3,103,3061,8191,9343,131071,524287,1015423],98)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h381 : ¬Seed257Restricted.possible {37,61} s381 := by
  apply Seed257Restricted.cut {37,61} 15 0x29e73290e30f833e0e77386380e3802988e2838a03c00a238a8280aca000aa0a02b2800a8690 _ [] (by decide +kernel)
  simp

def s382 : S := (896928,[103,3061,7933,8191,131071,524287,896927],96)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h382 : ¬Seed257Restricted.possible {37,61} s382 := by
  apply Seed257Restricted.cut {37,61} 13 0x2a6630cf883e30f0a281a60a62029a0a4a0e0e200a6338288a0690a62398c388a038c2980 _ [] (by decide +kernel)
  simp

def s383 : S := (1048574,[103,3061,9343,131071,786431,1015423,1048447,1048573],124)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h383 : ¬Seed257Restricted.possible {37,61} s383 := by
  apply Seed257Restricted.cut {37,61} 13 0x28ca0e878df8789ce00aa00388a0a320d38a60b0a3830b1c0f28338690 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
