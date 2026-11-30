import Seven257Oracle
import Seven257Oc1f1c98363

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s256 : S := (1689608,[73,127,1663,7927,16381,24481,131071,524287,1572511],118)
theorem h256 : Closed CapacityOracle.transition s256 := by
  apply certify 13 _ [s255] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h255

def s257 : S := (1572512,[73,127,1663,7927,16381,24481,49141,131071,524287],113)
theorem h257 : Closed CapacityOracle.transition s257 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s258 : S := (1157342,[127,1663,16381,24481,49141,131071,524287,1157341],114)
theorem h258 : Closed CapacityOracle.transition s258 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s259 : S := (33548288,[73,127,1663,7927,16381,24481,1048573,4194271,6290047],126)
theorem h259 : Closed CapacityOracle.transition s259 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

end CapacityFrontier
