import Seven257Restricted
import Seven257Post31BothG99
import Seven257Post31BothG100
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s303 : S := (262112,[3,37,61,4937,8191,131071],51)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h303 : ¬Seed257Restricted.possible {37,61} s303 := by
  apply Seed257Restricted.cut {37,61} 15 0x289e29ea0e0e63e002aa000e86a00b382848028a1a7cd2983886890e608a688299ca1c8e4a0a0800 _ [s299,s302] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h299,h302⟩

def s304 : S := (131072,[3,37,61,4937,8191,131071],51)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h304 : ¬Seed257Restricted.possible {37,61} s304 := by
  apply Seed257Restricted.cut {37,61} 16 0xe78e1e2689e288a20398e20ca2288688d28a082888298ce322882800f0000 _ [s303] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h303

def s305 : S := (4938,[3,37,61,4937],21)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h305 : ¬Seed257Restricted.possible {37,61} s305 := by
  apply Seed257Restricted.cut {37,61} 20 0xa7888ce38298a60e284c88ca70ca220a22288028e32888e002e0a8000e662870 _ [s304] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h304

end Seven257Post31Both
