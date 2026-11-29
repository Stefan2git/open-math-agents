import Seven257Oracle
import Seven257Oc1f1c983143
import Seven257Oc1f1c983144
import Seven257Oc1f1c983145

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s584 : S := (98048,[3,127,1951,8191,61561,98047],61)
theorem h584 : Closed CapacityOracle.transition s584 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s585 : S := (61562,[3,127,383,1951,8191,61561],53)
theorem h585 : Closed CapacityOracle.transition s585 := by
  apply certify 17 _ [s579,s583,s584] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h579,h583,h584⟩

def s586 : S := (48768,[383,1951,8191,30781,48767],59)
theorem h586 : Closed CapacityOracle.transition s586 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s587 : S := (15608,[3,127,383,1951,8191,15391],51)
theorem h587 : Closed CapacityOracle.transition s587 := by
  apply certify 16 _ [s572,s585,s586] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h572,h585,h586⟩

end CapacityFrontier
