import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s300 : S := (2096894,[3,37,61,131071,315967,524287,2096893],84)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h300 : ¬Seed257Restricted.possible {37,61} s300 := by
  apply Seed257Restricted.cut {37,61} 14 0x3a980a2329838e0e00f2828ca03c3a38e2828ac2a0000aa2a280000ba840b2a6690aa00a284a600 _ [] (by decide +kernel)
  simp

def s301 : S := (1048448,[3,37,61,131071,315967,524287,1048447],83)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h301 : ¬Seed257Restricted.possible {37,61} s301 := by
  apply Seed257Restricted.cut {37,61} 15 0xf29da4289e0a02a0a4ba02a0e0e039aa800e870a82a069280a63380e20288cca2000 _ [s300] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h300

def s302 : S := (499712,[3,37,61,8191,131071,315967],57)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h302 : ¬Seed257Restricted.possible {37,61} s302 := by
  apply Seed257Restricted.cut {37,61} 14 0xe3a18c29a67380e2029ca629389838a60a0a20e0388c1b40a226230 _ [s301] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h301

end Seven257Post31Both
