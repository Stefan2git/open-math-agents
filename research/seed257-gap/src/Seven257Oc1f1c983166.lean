import Seven257Oracle
import Seven257Oc1f1c983165

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s664 : S := (1048448,[3,61,131071,524287,786271,974431,1048447],99)
theorem h664 : Closed CapacityOracle.transition s664 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s665 : S := (974432,[3,37,61,823,8191,131071,524287,786271],87)
theorem h665 : Closed CapacityOracle.transition s665 := by
  apply certify 15 _ [s661,s663] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h661,h663⟩

def s666 : S := (786432,[3,37,61,823,8191,131071,524287,786271],87)
theorem h666 : Closed CapacityOracle.transition s666 := by
  apply certify 17 _ [s665,s664] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h665,h664⟩

def s667 : S := (786272,[3,37,61,823,8191,24571,131071,524287],82)
theorem h667 : Closed CapacityOracle.transition s667 := by
  apply certify 15 _ [s660] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h660

end CapacityFrontier
