import Seven257Oracle
import Seven257Oc1f1c98329
import Seven257Oc1f1c98330

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s124 : S := (115932,[61,127,751,1663,8191,115931],59)
theorem h124 : Closed CapacityOracle.transition s124 := by
  apply certify 20 _ [s123,s120,s122] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h123,h120,h122⟩

def s125 : S := (524288,[3,127,1663,8191,9661,91621,131071,524287],94)
theorem h125 : Closed CapacityOracle.transition s125 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s126 : S := (115932,[3,127,1663,8191,9661,91621],58)
theorem h126 : Closed CapacityOracle.transition s126 := by
  apply certify 18 _ [s125] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h125

def s127 : S := (48768,[3,61,127,751,1663,8191,9661],57)
theorem h127 : Closed CapacityOracle.transition s127 := by
  apply certify 22 _ [s119,s124,s126] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h119,h124,h126⟩

end CapacityFrontier
