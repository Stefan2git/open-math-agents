import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s192 : S := (499712,[37,127,1663,8191,36767,131071,499711],83)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h192 : ¬Seed257Restricted.possible {37,61} s192 := by
  apply Seed257Restricted.cut {37,61} 14 0x29e30e9e302a800b32884a688a0e82838128ce1a438cfc3c30a286380a40f98c0e26328a0c0f30c _ [] (by decide +kernel)
  simp

def s193 : S := (3405824,[37,61,127,1663,36767,131071,262111,524287],94)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h193 : ¬Seed257Restricted.possible {37,61} s193 := by
  apply Seed257Restricted.cut {37,61} 12 0x3e7a00e28a670338c28e0a0a300e3383838a028ce288a000a22828a800 _ [] (by decide +kernel)
  simp

def s194 : S := (262112,[37,61,127,1663,36767,131071,262111],75)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h194 : ¬Seed257Restricted.possible {37,61} s194 := by
  apply Seed257Restricted.cut {37,61} 15 0xa7888da4a02ea0a23cc0f0e038a03a4f0a2a00a2c00e7fe30a24a70f00f92cc3cca0288a0a328000e36a100 _ [s193] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h193

end Seven257Post31Both
