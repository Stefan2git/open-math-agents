import Seven257Oracle
import Seven257Oc1f1c98337

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s152 : S := (131072,[13,47,127,7247,8191,15583,131071],69)
theorem h152 : Closed CapacityOracle.transition s152 := by
  apply certify 19 _ [s151] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h151

def s153 : S := (15584,[13,47,127,487,7247,8191],47)
theorem h153 : Closed CapacityOracle.transition s153 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

def s154 : S := (7248,[3,13,47,127,151,487],30)
theorem h154 : Closed CapacityOracle.transition s154 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s155 : S := (28388,[13,127,487,6143,8191,28387],56)
theorem h155 : Closed CapacityOracle.transition s155 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end CapacityFrontier
