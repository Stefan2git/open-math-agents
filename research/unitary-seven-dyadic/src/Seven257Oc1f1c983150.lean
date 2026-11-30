import Seven257Oracle
import Seven257Oc1f1c983149

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s600 : S := (1048574,[3,383,1663,37591,131071,499711,1048447,1048573],108)
theorem h600 : Closed CapacityOracle.transition s600 := by
  apply certify 19 _ [s599] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h599

def s601 : S := (786432,[383,1663,8191,37591,131071,499711,524287,786431],118)
theorem h601 : Closed CapacityOracle.transition s601 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s602 : S := (499712,[3,61,383,1663,8191,37591,131071],68)
theorem h602 : Closed CapacityOracle.transition s602 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s603 : S := (1048448,[383,1663,37591,131071,374783,524287,1048447],105)
theorem h603 : Closed CapacityOracle.transition s603 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end CapacityFrontier
