import Seven257Oracle
import Seven257Oc1f1c983166

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s668 : S := (524288,[3,37,61,823,8191,24571,131071,524287],82)
theorem h668 : Closed CapacityOracle.transition s668 := by
  apply certify 17 _ [s667,s666] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h667,h666⟩

def s669 : S := (2096894,[3,37,823,24571,131071,499711,524287,2096893],103)
theorem h669 : Closed CapacityOracle.transition s669 := by
  apply certify 24 _ [] (by decide +kernel)
  simp

def s670 : S := (786432,[3,37,823,8191,24571,131071,499711,524287],95)
theorem h670 : Closed CapacityOracle.transition s670 := by
  apply certify 17 _ [s669] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h669

def s671 : S := (524288,[3,37,823,8191,24571,131071,499711],76)
theorem h671 : Closed CapacityOracle.transition s671 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

end CapacityFrontier
