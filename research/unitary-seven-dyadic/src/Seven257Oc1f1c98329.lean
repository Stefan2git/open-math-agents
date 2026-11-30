import Seven257Oracle
import Seven257Oc1f1c98328

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s116 : S := (524288,[61,751,1663,9661,131071,195071,524221,524287],108)
theorem h116 : Closed CapacityOracle.transition s116 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s117 : S := (524222,[3,61,1663,9661,131071,190753,524221],81)
theorem h117 : Closed CapacityOracle.transition s117 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s118 : S := (190754,[3,61,1663,8191,9661,131071,190753],75)
theorem h118 : Closed CapacityOracle.transition s118 := by
  apply certify 15 _ [s117] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h117

def s119 : S := (131072,[3,61,127,751,1663,8191,9661,131071],74)
theorem h119 : Closed CapacityOracle.transition s119 := by
  apply certify 19 _ [s115,s116,s118] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h115,h116,h118⟩

end CapacityFrontier
