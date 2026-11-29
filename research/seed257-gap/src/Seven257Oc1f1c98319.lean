import Seven257Oracle
import Seven257Oc1f1c98318

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s76 : S := (154592,[61,6007,8191,24571,26407,131071,154591],91)
theorem h76 : Closed CapacityOracle.transition s76 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s77 : S := (131072,[61,4831,6007,8191,24571,26407],69)
theorem h77 : Closed CapacityOracle.transition s77 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s78 : S := (8192,[61,3301,4831,6007,6143,8191],64)
theorem h78 : Closed CapacityOracle.transition s78 := by
  apply certify 20 _ [s77,s75,s76] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h77,h75,h76⟩

def s79 : S := (6008,[3,61,751,3301,4831],37)
theorem h79 : Closed CapacityOracle.transition s79 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end CapacityFrontier
