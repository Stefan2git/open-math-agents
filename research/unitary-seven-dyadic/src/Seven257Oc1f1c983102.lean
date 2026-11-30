import Seven257Oracle
import Seven257Oc1f1c983101

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s408 : S := (1572512,[49141,97927,131071,240607,253951,524287,1048447],120)
theorem h408 : Closed CapacityOracle.transition s408 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s409 : S := (524288,[8191,49141,97927,131071,240607,253951,524287],113)
theorem h409 : Closed CapacityOracle.transition s409 := by
  apply certify 18 _ [s408] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h408

def s410 : S := (240608,[31,73,103,8191,49141,97927,131071],76)
theorem h410 : Closed CapacityOracle.transition s410 := by
  apply certify 16 _ [s407] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h407

def s411 : S := (2096894,[73,49141,97927,131071,210943,253951,524287,1048447],126)
theorem h411 : Closed CapacityOracle.transition s411 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

end CapacityFrontier
