import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s135 : S := (253952,[31,191,8191,9343,24571,52813,131071],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h135 : ¬Seed257Restricted.possible {37,61} s135 := by
  apply Seed257Restricted.cut {37,61} 19 0x3e3ccce0e13e0a20ba4a0e0a2139c0e33828828879388ca0029e786903cca2828038c833838cc284 _ [] (by decide +kernel)
  simp

def s136 : S := (1572512,[31,191,9343,26407,131071,524287,1048447,1572511],113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h136 : ¬Seed257Restricted.possible {37,61} s136 := by
  apply Seed257Restricted.cut {37,61} 13 0x38d8da60a26283869a3c38cc2939a60288d0a4389e24a28869380ca328700 _ [] (by decide +kernel)
  simp

def s137 : S := (1048448,[31,191,8191,9343,26407,49141,131071,524287],101)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h137 : ¬Seed257Restricted.possible {37,61} s137 := by
  apply Seed257Restricted.cut {37,61} 15 0x2a280a2a02c7a200ce8828da8029380e6898a38739338c03fa038a200e3283840e4a282870e3238884e0 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
