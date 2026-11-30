import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s282 : S := (786272,[3,37,823,8191,24571,131071,499711],76)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h282 : ¬Seed257Restricted.possible {37,61} s282 := by
  apply Seed257Restricted.cut {37,61} 19 0x38e2220e328830a6e2a80ac07a8032a0a808cd0e802889c8e82802a0c2a0a0e038228880 _ [] (by decide +kernel)
  simp

def s283 : S := (4194272,[3,37,823,24571,499711,524287,2096893,4194271],108)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h283 : ¬Seed257Restricted.possible {37,61} s283 := by
  apply Seed257Restricted.cut {37,61} 21 0x3b88fa0e8ba8ac0000ba0a0e6aa0003a0eaac2aa0000028e2928a2a00003aaa80003aa02b00a0288800 _ [] (by decide +kernel)
  simp

def s284 : S := (2096894,[3,37,823,24571,131071,499711,524287,2096893],103)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h284 : ¬Seed257Restricted.possible {37,61} s284 := by
  apply Seed257Restricted.cut {37,61} 12 0xe3383d838fce1e9c0e783a80038eda03a00a28803890e669ea80000 _ [s283] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h283

end Seven257Post31Both
