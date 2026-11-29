import Seven257Oracle
import Seven257Oc1f1c983164

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s660 : S := (786432,[3,37,61,823,8191,24571,131071,524287],82)
theorem h660 : Closed CapacityOracle.transition s660 := by
  apply certify 15 _ [s659,s658] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h659,h658⟩

def s661 : S := (1685504,[3,37,61,131071,524287,786271,1048447,1685503],105)
theorem h661 : Closed CapacityOracle.transition s661 := by
  apply certify 24 _ [] (by decide +kernel)
  simp

def s662 : S := (465564192,[3,37,61,131071,786271,1048447,1048573,1685503],106)
theorem h662 : Closed CapacityOracle.transition s662 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s663 : S := (1685504,[3,37,61,131071,786271,1048447,1048573,1685503],106)
theorem h663 : Closed CapacityOracle.transition s663 := by
  apply certify 14 _ [s662] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h662

end CapacityFrontier
