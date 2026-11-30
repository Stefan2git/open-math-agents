import Seven257Restricted
import Seven257Post31Only37G157
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s474 : S := (33554168,[73,383,823,3967,8191,786431,1048573,33554167],110)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h474 : ¬Seed257Restricted.possible {37,61} s474 := by
  apply Seed257Restricted.cut {37,61} 11 0x2b8c38ca04a28e30e228028e20a2280e328038cce038ca0e30e804e328c383cc78d6929838a311 _ [] (by decide +kernel)
  simp

def s475 : S := (1048574,[73,383,823,3967,8191,131071,524287,786431],101)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h475 : ¬Seed257Restricted.possible {37,61} s475 := by
  apply Seed257Restricted.cut {37,61} 14 0xedaa42893888690e98388d8a0380a783898c3838813cd3cda40 _ [s473] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h473

def s476 : S := (1048448,[73,383,823,3967,131071,524287,786431,1048447],108)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h476 : ¬Seed257Restricted.possible {37,61} s476 := by
  apply Seed257Restricted.cut {37,61} 14 0x39e239e0a00a27738289688a1a780a48e00e63e9320e8383983288870388388a0879a2240 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
