import Seven257Restricted
import Seven257Post31BothG61
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s186 : S := (1048448,[3,61,1663,37591,98047,524287,1048447],85)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h186 : ¬Seed257Restricted.possible {37,61} s186 := by
  apply Seed257Restricted.cut {37,61} 12 0x3998ea06988e00ea0a829a70f80e830038a0e62838e4a20a300f3ca38000a283838e0a0b30a328038a22800 _ [] (by decide +kernel)
  simp

def s187 : S := (262112,[3,61,1663,8191,37591,98047],59)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h187 : ¬Seed257Restricted.possible {37,61} s187 := by
  apply Seed257Restricted.cut {37,61} 16 0xa3828ca033e2988389ce02a830f1e4a20a00e928cce080f3e34cca60cc28b280289e0ca80e438dc0a2200 _ [s186] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h186

def s188 : S := (98048,[3,61,383,1663,8191,37591],51)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h188 : ¬Seed257Restricted.possible {37,61} s188 := by
  apply Seed257Restricted.cut {37,61} 12 0xb328288288c69a24a20e0e3280e2381a22844a8988339a223888a20a2202a000 _ [s185] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h185

end Seven257Post31Both
