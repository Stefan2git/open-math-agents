import Seven257Restricted
import Seven257Post31BothG66
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s201 : S := (653918208,[3,37,127,1663,31231,131071,2096893,50200573],99)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h201 : ¬Seed257Restricted.possible {37,61} s201 := by
  apply Seed257Restricted.cut {37,61} 16 0x388a230a72a1828cbc38b302a330e2cc0e22883aa42a03ba00aa000aa0a0a2a8a002aa0000000 _ [] (by decide +kernel)
  simp

def s202 : S := (50200574,[3,37,127,1663,31231,131071,2096893,25100287],98)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h202 : ¬Seed257Restricted.possible {37,61} s202 := by
  apply Seed257Restricted.cut {37,61} 15 0xe3e34e8a3c0f8a000a282e0028a0a1a23cc78e0f1e8698a84e38a200f87a9aa0000000 _ [s200] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h200

def s203 : S := (25100288,[3,37,127,383,1663,31231,131071,2096893],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h203 : ¬Seed257Restricted.possible {37,61} s203 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e80aa070a273b4e3a0a82428a812ec1c028b30a4a60a73838a6aa002aa000a2a80aa00000 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
