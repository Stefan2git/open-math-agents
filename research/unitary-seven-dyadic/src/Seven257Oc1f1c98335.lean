import Seven257Oracle
import Seven257Oc1f1c98318

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s140 : S := (6008,[13,61,751,1523,4831],38)
theorem h140 : Closed CapacityOracle.transition s140 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s141 : S := (1524,[13,61,151,751,1523],33)
theorem h141 : Closed CapacityOracle.transition s141 := by
  apply certify 23 _ [s140] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h140

def s142 : S := (752,[3,13,47,61,127,151],27)
theorem h142 : Closed CapacityOracle.transition s142 := by
  apply certify 17 _ [s74] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h74

def s143 : S := (1004744,[13,61,127,8191,9661,18013,131071,524287],89)
theorem h143 : Closed CapacityOracle.transition s143 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

end CapacityFrontier
