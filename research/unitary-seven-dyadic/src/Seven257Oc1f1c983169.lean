import Seven257Oracle
import Seven257Oc1f1c983163
import Seven257Oc1f1c983168

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s676 : S := (19752,[3,37,61,823,6143,8191],44)
theorem h676 : Closed CapacityOracle.transition s676 := by
  apply certify 18 _ [s655,s675] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h655,h675⟩

def s677 : S := (6144,[3,3,37,61,823],20)
theorem h677 : Closed CapacityOracle.transition s677 := by
  apply certify 16 _ [s654] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h654

def s678 : S := (1048448,[3,37,61,131071,315967,524287,1048447],83)
theorem h678 : Closed CapacityOracle.transition s678 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s679 : S := (315968,[3,37,61,4937,8191,131071],51)
theorem h679 : Closed CapacityOracle.transition s679 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

end CapacityFrontier
