import Seven257Restricted
import Seven257Post31BothG56
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s171 : S := (1495232,[3,61,383,1663,37591,131071,262111,524287],92)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h171 : ¬Seed257Restricted.possible {37,61} s171 := by
  apply Seed257Restricted.cut {37,61} 13 0xe93838838e0e2338284a2230a230a328280f332888328828288800 _ [s169] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h169

def s172 : S := (25100288,[3,383,1663,37591,131071,262111,1048573,15990781],111)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h172 : ¬Seed257Restricted.possible {37,61} s172 := by
  apply Seed257Restricted.cut {37,61} 11 0x3b3c83ccce00e338380e93838a0298ce33a00e28e8000a28ae8000a23a802a801 _ [] (by decide +kernel)
  simp

def s173 : S := (15990782,[3,383,1663,37591,131071,262111,1048573,7995391],110)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h173 : ¬Seed257Restricted.possible {37,61} s173 := by
  apply Seed257Restricted.cut {37,61} 18 0x3a4e0e3387f93e4c0e34e03e0e4f83930e34e0e0b32c30e2288a200a2810bc0ba02a00a82a02a0a00e4 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
