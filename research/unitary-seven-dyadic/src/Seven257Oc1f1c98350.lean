import Seven257Oracle
import Seven257Oc1f1c98344

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s200 : S := (752,[47,61,103,383,607],32)
theorem h200 : Closed CapacityOracle.transition s200 := by
  apply certify 17 _ [s178] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h178

def s201 : S := (608,[19,47,61,103,383],27)
theorem h201 : Closed CapacityOracle.transition s201 := by
  apply certify 26 _ [s177] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h177

def s202 : S := (1001984,[19,103,751,3061,8191,15583,131071,524287],91)
theorem h202 : Closed CapacityOracle.transition s202 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s203 : S := (465272,[19,103,751,3061,8191,15583,131071],72)
theorem h203 : Closed CapacityOracle.transition s203 := by
  apply certify 15 _ [s202] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h202

end CapacityFrontier
