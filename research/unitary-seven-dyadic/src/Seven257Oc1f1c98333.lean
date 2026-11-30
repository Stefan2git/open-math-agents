import Seven257Oracle
import Seven257Oc1f1c98331

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s132 : S := (9012,[3,61,127,751,1663,4831,8191],56)
theorem h132 : Closed CapacityOracle.transition s132 := by
  apply certify 15 _ [s127] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h127

def s133 : S := (499712,[61,1663,49141,131071,154591,190753],80)
theorem h133 : Closed CapacityOracle.transition s133 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s134 : S := (31232,[61,127,751,1663,4831,24571],56)
theorem h134 : Closed CapacityOracle.transition s134 := by
  apply certify 19 _ [s133] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h133

def s135 : S := (15494,[61,127,751,1663,4831,6143],54)
theorem h135 : Closed CapacityOracle.transition s135 := by
  apply certify 19 _ [s134] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h134

end CapacityFrontier
