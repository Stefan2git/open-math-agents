import Seven257Oracle
import Seven257Oc1f1c98342
import Seven257Oc1f1c98343
import Seven257Oc1f1c98354

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s244 : S := (152,[3,19,47,61,103],20)
theorem h244 : Closed CapacityOracle.transition s244 := by
  apply certify 21 _ [s217,s216,s218] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h217,h216,h218⟩

def s245 : S := (104,[3,13,19,47,61],17)
theorem h245 : Closed CapacityOracle.transition s245 := by
  apply certify 17 _ [s172,s171] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h172,h171⟩

def s246 : S := (62,[3,13,19,31,47],16)
theorem h246 : Closed CapacityOracle.transition s246 := by
  apply certify 23 _ [] (by decide +kernel)
  simp

def s247 : S := (48,[3,3,13,19,31],12)
theorem h247 : Closed CapacityOracle.transition s247 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

end CapacityFrontier
