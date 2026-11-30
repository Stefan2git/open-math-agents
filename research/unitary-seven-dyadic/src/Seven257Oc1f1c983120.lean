import Seven257Oracle
import Seven257Oc1f1c983111
import Seven257Oc1f1c983112
import Seven257Oc1f1c98399

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s480 : S := (3968,[3,31,73,103,3061],27)
theorem h480 : Closed CapacityOracle.transition s480 := by
  apply certify 18 _ [s396,s447,s451] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h396,h447,h451⟩

def s481 : S := (3062,[3,31,73,103,1531],26)
theorem h481 : Closed CapacityOracle.transition s481 := by
  apply certify 26 _ [] (by decide +kernel)
  simp

def s482 : S := (98048,[103,383,7927,8191,9343,49141],66)
theorem h482 : Closed CapacityOracle.transition s482 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s483 : S := (7928,[73,103,383,6143,7927],43)
theorem h483 : Closed CapacityOracle.transition s483 := by
  apply certify 16 _ [s482] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h482

end CapacityFrontier
