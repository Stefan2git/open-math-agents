import Seven257Restricted
import Seven257Post31BothG4
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s15 : S := (194912,[8191,15583,49141,123127,131071,194911],90)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h15 : ¬Seed257Restricted.possible {37,61} s15 := by
  apply Seed257Restricted.cut {37,61} 17 0xa789e22039e378880e228728698de3286380029a630e232863282338380a2280288a084 _ [s14] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h14

def s16 : S := (131072,[6091,8191,15583,24571,30781],65)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h16 : ¬Seed257Restricted.possible {37,61} s16 := by
  apply Seed257Restricted.cut {37,61} 11 0x39ce4a48cf838c0a2220e68838a20c288890e83838ca08289288880 _ [] (by decide +kernel)
  simp

def s17 : S := (30782,[6091,8191,15391,15583,24571],64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h17 : ¬Seed257Restricted.possible {37,61} s17 := by
  apply Seed257Restricted.cut {37,61} 18 0xe8d39a0a68388288880298ca1e0a24e260a20a22330338ca08390e22220e638382288288828288281a34 _ [s15] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h15

end Seven257Post31Both
