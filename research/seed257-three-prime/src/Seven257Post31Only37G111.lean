import Seven257Restricted
import Seven257Post31Only37G110
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s333 : S := (786272,[31,73,103,8191,24481,24571,131071],73)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h333 : ¬Seed257Restricted.possible {37,61} s333 := by
  apply Seed257Restricted.cut {37,61} 15 0x3a32890a2860b2830cb229ca7cca0a21289a6828628838a000e2a038a0f8e00a800e284280 _ [] (by decide +kernel)
  simp

def s334 : S := (131072,[31,73,103,8191,24481,24571],56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h334 : ¬Seed257Restricted.possible {37,61} s334 := by
  apply Seed257Restricted.cut {37,61} 17 0xe9a2698a20292303be70e3270a239c28a1a6929380b3a000ce0b6330a100 _ [s332] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h332

def s335 : S := (24482,[31,73,103,6143,8191,24481],54)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h335 : ¬Seed257Restricted.possible {37,61} s335 := by
  apply Seed257Restricted.cut {37,61} 13 0x288cca48a32879a43e0a20e31a2286890ac02a28228040e2286894 _ [s334,s333] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h334,h333⟩

end Seven257Post31Only37
