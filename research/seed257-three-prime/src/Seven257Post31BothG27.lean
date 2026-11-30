import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s81 : S := (786432,[13,8191,75181,98047,131071,499423,524287,786431],120)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h81 : ¬Seed257Restricted.possible {37,61} s81 := by
  apply Seed257Restricted.cut {37,61} 15 0x39a69c298cce038ce07f80e338384e0320a0ce278da58cce21a243a234e4a6282820a0388c8c380 _ [] (by decide +kernel)
  simp

def s82 : S := (811562,[3,8191,75181,98047,131071,524287,811561],99)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h82 : ¬Seed257Restricted.possible {37,61} s82 := by
  apply Seed257Restricted.cut {37,61} 15 0x3a662288e2398c0ac00e383e0ea16933a0a200f0e23883028a6038f22880a00a23270 _ [] (by decide +kernel)
  simp

def s83 : S := (405782,[3,8191,75181,98047,131071,405781],79)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h83 : ¬Seed257Restricted.possible {37,61} s83 := by
  apply Seed257Restricted.cut {37,61} 14 0xe379a2222438e980e738c328832880e6028a2880a0a830a20a8228820a230c0e22280 _ [s82] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h82

end Seven257Post31Both
