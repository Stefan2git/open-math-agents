import Seven257Restricted
import Seven257Post31BothG70
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s213 : S := (15494,[3,13,37,61,127,1531],30)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h213 : ¬Seed257Restricted.possible {37,61} s213 := by
  apply Seed257Restricted.cut {37,61} 12 0xf8cce0289e23603e60a2028ac2800e26288ce20e23038c39e0e32820e0a88632a0828e298028a0a28e0000 _ [s212] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h212

def s214 : S := (123128,[3,127,1531,15391,31231],44)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h214 : ¬Seed257Restricted.possible {37,61} s214 := by
  apply Seed257Restricted.cut {37,61} 14 0x3a638e290398a620e72833988cce6333ca002a803fc0a8000e6288738aa0282a080a88800 _ [] (by decide +kernel)
  simp

def s215 : S := (31232,[3,61,127,1531,15391],35)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h215 : ¬Seed257Restricted.possible {37,61} s215 := by
  apply Seed257Restricted.cut {37,61} 16 0x2e26220a6231b88a12388692829884e383f838880e42922886a8282a80c02a03a880a0688a10 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
