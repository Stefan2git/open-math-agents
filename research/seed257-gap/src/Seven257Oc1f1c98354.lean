import Seven257Oracle
import Seven257Oc1f1c98353

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s216 : S := (6008,[61,103,907,6007],31)
theorem h216 : Closed CapacityOracle.transition s216 := by
  apply certify 27 _ [s215] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h215

def s217 : S := (228,[3,19,47,61,103],20)
theorem h217 : Closed CapacityOracle.transition s217 := by
  apply certify 17 _ [s214] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h214

def s218 : S := (608,[47,61,103,191,607],31)
theorem h218 : Closed CapacityOracle.transition s218 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

def s219 : S := (9662,[3,47,61,103,8191,9661],42)
theorem h219 : Closed CapacityOracle.transition s219 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

end CapacityFrontier
