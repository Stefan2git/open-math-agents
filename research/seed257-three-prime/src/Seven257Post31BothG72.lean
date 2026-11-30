import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s216 : S := (4194272,[3,61,127,1531,246247,524287,4194271],80)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h216 : ¬Seed257Restricted.possible {37,61} s216 := by
  apply Seed257Restricted.cut {37,61} 16 0x39aa338a000f9838838cd2e270a2c284be88da24e622892a7029a800002aa0aaa00000a82aa00a0ae02800 _ [] (by decide +kernel)
  simp

def s217 : S := (49938432,[3,61,127,131071,246247,524287,3135487],86)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h217 : ¬Seed257Restricted.possible {37,61} s217 := by
  apply Seed257Restricted.cut {37,61} 14 0x28a3880e2378a8281a40e2882a0e0a0e3429a4a028a0a069fe6902aa0038aa2b000eaa80004aa10388dcb300 _ [] (by decide +kernel)
  simp

def s218 : S := (3135488,[3,61,127,1531,131071,246247,524287],75)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h218 : ¬Seed257Restricted.possible {37,61} s218 := by
  apply Seed257Restricted.cut {37,61} 12 0xa2268a620a70a88c29388a370e84a284a600289a688d28a0a13a6e00a80ac280a2400 _ [s216] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h216

end Seven257Post31Both
