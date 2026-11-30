import Seven257Restricted
import Seven257Post31Only37G32
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s99 : S := (1572512,[13,191,8191,18541,63463,131071,1048573,1572511],108)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h99 : ¬Seed257Restricted.possible {37,61} s99 := by
  apply Seed257Restricted.cut {37,61} 12 0xa78dca22800a788e1e038dc398e31ce33730a60e388a02f0038e00 _ [s98] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h98

def s100 : S := (50320352,[13,191,18541,63463,131071,524287,1048447,50320351],119)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h100 : ¬Seed257Restricted.possible {37,61} s100 := by
  apply Seed257Restricted.cut {37,61} 14 0x389ce3e82c00e629a373203e0fe0b02a300b0a3830e8c2828800f8288e0288a01f29ca300 _ [] (by decide +kernel)
  simp

def s101 : S := (1572512,[13,191,18541,49141,63463,131071,524287,1048447],109)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h101 : ¬Seed257Restricted.possible {37,61} s101 := by
  apply Seed257Restricted.cut {37,61} 12 0x3888cdf8dc38c0fc2a0a1fc3f8287039029988ce3239e0380f286a138383882838c800 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
