import Seven257Oracle
import Seven257Oc1f1c983131

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s528 : S := (3848,[3,13,37,487,1523],26)
theorem h528 : Closed CapacityOracle.transition s528 := by
  apply certify 22 _ [s527] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h527

def s529 : S := (1524,[3,3,13,37,127,487],24)
theorem h529 : Closed CapacityOracle.transition s529 := by
  apply certify 21 _ [s524] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h524

def s530 : S := (15584,[13,37,127,4603,8191,15583],51)
theorem h530 : Closed CapacityOracle.transition s530 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

def s531 : S := (8192,[13,37,127,487,4603,8191],46)
theorem h531 : Closed CapacityOracle.transition s531 := by
  apply certify 24 _ [s530] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h530

end CapacityFrontier
