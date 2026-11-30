import Seven257Restricted
import Seven257Post31BothG5
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s18 : S := (15584,[6091,6143,8191,15391,15583],62)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h18 : ¬Seed257Restricted.possible {37,61} s18 := by
  apply Seed257Restricted.cut {37,61} 17 0x39e6280e330e22809ca0e21f8ca60a7929e63793980e630a673838280e100288888a0a0e0880 _ [s17,s16] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h17,h16⟩

def s19 : S := (6144,[13,37,487,6091,6143],39)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h19 : ¬Seed257Restricted.possible {37,61} s19 := by
  apply Seed257Restricted.cut {37,61} 19 0xe383c288283887cc298c398c2839ca09c398c788a21a438888388ca08c880a282872338a0880a20 _ [s18] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h18

def s20 : S := (6092,[3,487,3847,6091],31)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h20 : ¬Seed257Restricted.possible {37,61} s20 := by
  apply Seed257Restricted.cut {37,61} 12 0x299a224e0e67928223720f838a66028883e2224a22202e13ca0e6a04a0280 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
