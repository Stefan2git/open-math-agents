import Seven257Restricted
import Seven257Post31Only37G14
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s45 : S := (3405824,[73,761,1663,97927,126943,131071,524287],92)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h45 : ¬Seed257Restricted.possible {37,61} s45 := by
  apply Seed257Restricted.cut {37,61} 13 0x3f28c32880a4e98a0a2122e30e208a28782c0a338038a248a773982c0a628380e328078ce12980 _ [] (by decide +kernel)
  simp

def s46 : S := (9344,[73,761,1663,3967,6121],47)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h46 : ¬Seed257Restricted.possible {37,61} s46 := by
  apply Seed257Restricted.cut {37,61} 17 0x28da7a00e2423a088a22203e60fe02c82e34a0f8328028a0e1a4c0e380b208e22320a03ca018 _ [s44,s45] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h44,h45⟩

def s47 : S := (6122,[73,761,1663,3061,3967],46)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h47 : ¬Seed257Restricted.possible {37,61} s47 := by
  apply Seed257Restricted.cut {37,61} 16 0x29a6a7a2038e0e80e8300e288700e28a200ca782e8238880b623200f628228832888ce0c8284e60a7830 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
