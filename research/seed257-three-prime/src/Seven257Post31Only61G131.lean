import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s393 : S := (1048448,[61,4831,49141,131071,309823,524287,1048447],104)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h393 : ¬Seed257Restricted.possible {37,61} s393 := by
  apply Seed257Restricted.cut {37,61} 12 0x29f98288380e982e938cc0e32838cc029a48ce6320f3838c288a0e0e03c3a0800 _ [] (by decide +kernel)
  simp

def s394 : S := (309824,[61,4831,8191,49141,131071,309823],78)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h394 : ¬Seed257Restricted.possible {37,61} s394 := by
  apply Seed257Restricted.cut {37,61} 13 0xf8ce0e3203a08e08a2243829e4f8838ca220a0a200a28280288a080 _ [s393] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h393

def s395 : S := (15990782,[47,103,4831,262111,524287,1572511,4194271,7995391],123)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h395 : ¬Seed257Restricted.possible {37,61} s395 := by
  apply Seed257Restricted.cut {37,61} 14 0x2cca20a20e30e3380a09f39ce43f0f828439d328886988ce0c8de600f8333c38a00e82a02880 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
