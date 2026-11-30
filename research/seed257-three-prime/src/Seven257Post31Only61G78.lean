import Seven257Restricted
import Seven257Post31Only61G60
import Seven257Post31Only61G63
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s234 : S := (4832,[3,61,127,151,751,1663],38)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h234 : ¬Seed257Restricted.possible {37,61} s234 := by
  apply Seed257Restricted.cut {37,61} 16 0x3889a0ea2072a80a0a2030298e30b1e223e0a0a82801ca63280a60ce20b20a0e202838e08e8282800 _ [s182,s190] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h182,h190⟩

def s235 : S := (131072,[61,127,1663,3623,6007,131071],61)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h235 : ¬Seed257Restricted.possible {37,61} s235 := by
  apply Seed257Restricted.cut {37,61} 16 0x38a3369689e23382883836e628003e830fa08a032a2280c00a228866890ca2226939a4289f4a0281 _ [] (by decide +kernel)
  simp

def s236 : S := (3624,[61,127,751,1663,3623],41)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h236 : ¬Seed257Restricted.possible {37,61} s236 := by
  apply Seed257Restricted.cut {37,61} 17 0xa282682822883830e69e938ce1829203ce0e0e0a08e2038839a4c8ce0a083888869280 _ [s235] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h235

end Seven257Post31Only61
