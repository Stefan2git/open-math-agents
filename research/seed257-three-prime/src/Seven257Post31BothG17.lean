import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s51 : S := (56702,[3,8191,15607,52813,56701],56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h51 : ¬Seed257Restricted.possible {37,61} s51 := by
  apply Seed257Restricted.cut {37,61} 16 0x2ca6829a386a2002e39a0a7a0288a128e34389a8029a90a800a72828800f88c0a332a0e0e0e3202c00 _ [] (by decide +kernel)
  simp

def s52 : S := (16382,[3,443,3301,15607,16381],46)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h52 : ¬Seed257Restricted.possible {37,61} s52 := by
  apply Seed257Restricted.cut {37,61} 14 0x3b82338733280e2362288288838de0a24a6380a0e830e82828804a6a11eb03e88c1a8520 _ [] (by decide +kernel)
  simp

def s53 : S := (15608,[3,443,1951,3301,8191],42)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h53 : ¬Seed257Restricted.possible {37,61} s53 := by
  apply Seed257Restricted.cut {37,61} 14 0x38da630e68698da50a28e338a00a803a8200b2834a28270a08a220 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
