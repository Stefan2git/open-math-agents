import Seven257Oracle
import Seven257Oc1f1c98373

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s296 : S := (126944,[127,8191,9343,9931,24571,126943],74)
theorem h296 : Closed CapacityOracle.transition s296 := by
  apply certify 19 _ [s295] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h295

def s297 : S := (19862,[127,3967,6143,8191,9343,19861],68)
theorem h297 : Closed CapacityOracle.transition s297 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s298 : S := (1572512,[13,191,8191,18541,63463,131071,1048573,1572511],108)
theorem h298 : Closed CapacityOracle.transition s298 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s299 : S := (1572512,[13,191,18541,63463,131071,524287,1048447,1572511],114)
theorem h299 : Closed CapacityOracle.transition s299 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end CapacityFrontier
