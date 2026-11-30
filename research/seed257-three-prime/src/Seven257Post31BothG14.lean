import Seven257Restricted
import Seven257Post31BothG13
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s42 : S := (402650112,[3,13,127,887,8191,15583,131071],62)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h42 : ¬Seed257Restricted.possible {37,61} s42 := by
  apply Seed257Restricted.cut {37,61} 13 0x3ca9a3280288a80ab00ea10e3380be329a02a69029a8003ea0a0000a788e1f878a3a00fa2a200000 _ [] (by decide +kernel)
  simp

def s43 : S := (131072,[3,13,127,887,8191,15583],45)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h43 : ¬Seed257Restricted.possible {37,61} s43 := by
  apply Seed257Restricted.cut {37,61} 16 0xa8f9ca6c28802da43e4ec28d8ce2280800aaa0a03a4e00a382802caaa03029a280aa0a02a280f280b000000 _ [s41,s40,s39] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h41,h40,h39⟩

def s44 : S := (15584,[3,13,127,887,8191,15583],45)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h44 : ¬Seed257Restricted.possible {37,61} s44 := by
  apply Seed257Restricted.cut {37,61} 14 0x2e80a29828b280a228e30ca8383a328c002ce0a28b00029b92a00a3c000 _ [s43,s42] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h43,h42⟩

end Seven257Post31Both
