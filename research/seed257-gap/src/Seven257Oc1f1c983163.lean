import Seven257Oracle
import Seven257Oc1f1c983162

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s652 : S := (3548,[3,61,103,3547],22)
theorem h652 : Closed CapacityOracle.transition s652 := by
  apply certify 16 _ [s651] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h651

def s653 : S := (31232,[3,823,8191,28411,31231],50)
theorem h653 : Closed CapacityOracle.transition s653 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s654 : S := (16382,[3,61,823,7103,8191],39)
theorem h654 : Closed CapacityOracle.transition s654 := by
  apply certify 16 _ [s653] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h653

def s655 : S := (31232,[3,37,61,823,6143,8191],44)
theorem h655 : Closed CapacityOracle.transition s655 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

end CapacityFrontier
