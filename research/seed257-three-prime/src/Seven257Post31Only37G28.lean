import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s84 : S := (49142,[3967,8191,18541,19861,24571],64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h84 : ¬Seed257Restricted.possible {37,61} s84 := by
  apply Seed257Restricted.cut {37,61} 14 0x2ca0a4e0de663f0e2280e24e60e13980e6283288282838824a20a22221 _ [] (by decide +kernel)
  simp

def s85 : S := (1048574,[3967,9931,16381,18541,24571,131071,1048573],101)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h85 : ¬Seed257Restricted.possible {37,61} s85 := by
  apply Seed257Restricted.cut {37,61} 15 0x39cfa0288a1390e368d0ce1a4e69ce338797838c4e76932338790a20e2039e0e21e370cce0e20e00 _ [] (by decide +kernel)
  simp

def s86 : S := (2031104,[9931,16381,18541,131071,524287,786271,2031103],114)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h86 : ¬Seed257Restricted.possible {37,61} s86 := by
  apply Seed257Restricted.cut {37,61} 14 0x298c9e328738360e2e0c38c8c7f80f82881e70cc38da5fe038a0e068928330a7287883833880298cce0a200 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
