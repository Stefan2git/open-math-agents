import Seven257Oracle
import Seven257Oc1f1c98351

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s208 : S := (131072,[47,103,607,1531,8191,15583,131071],72)
theorem h208 : Closed CapacityOracle.transition s208 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s209 : S := (15584,[47,103,487,607,1531,8191],50)
theorem h209 : Closed CapacityOracle.transition s209 := by
  apply certify 16 _ [s207] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h207

def s210 : S := (770048,[487,607,1531,8191,13183,131071,524287,770047],107)
theorem h210 : Closed CapacityOracle.transition s210 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s211 : S := (13184,[47,487,607,1531,8191,13183],57)
theorem h211 : Closed CapacityOracle.transition s211 := by
  apply certify 18 _ [s210] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h210

end CapacityFrontier
