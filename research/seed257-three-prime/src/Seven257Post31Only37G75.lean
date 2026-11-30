import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s225 : S := (333062340608,[3,127,191,1663,16381,149503,16777183,2147483647,137437872127,266286891007],184)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h225 : ¬Seed257Restricted.possible {37,61} s225 := by
  apply Seed257Restricted.cut {37,61} 17 0x3ca222820e332837a81a2a8000e7c3a0e800f3a4aa803aaaaa02aa00000000 _ [] (by decide +kernel)
  simp

def s226 : S := (235104829728,[3,127,191,1663,16381,149503,8126431,16777183,2147483647,137437872127],169)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h226 : ¬Seed257Restricted.possible {37,61} s226 := by
  apply Seed257Restricted.cut {37,61} 16 0xe38e2ea01029ba00289ce289288938dceea800ab00003a879feb8a00000f8f0a80a28aa02aaac0000000 _ [s225] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h225

def s227 : S := (167403061248,[3,127,191,1663,16381,149503,8126431,16777183,2147483647,137437872127],169)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h227 : ¬Seed257Restricted.possible {37,61} s227 := by
  apply Seed257Restricted.cut {37,61} 15 0xe298e298a080f6933dcce83302f92d2a0882834b7c3a00b86a10029a4e782900 _ [s226] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h226

end Seven257Post31Only37
