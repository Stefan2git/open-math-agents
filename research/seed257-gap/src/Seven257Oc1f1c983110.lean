import Seven257Oracle
import Seven257Oc1f1c983108
import Seven257Oc1f1c983109

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s440 : S := (131072,[31,73,6143,8191,12241,13183,131071],77)
theorem h440 : Closed CapacityOracle.transition s440 := by
  apply certify 21 _ [s436,s439] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h436,h439⟩

def s441 : S := (13184,[31,73,6143,8191,12241,13183],60)
theorem h441 : Closed CapacityOracle.transition s441 := by
  apply certify 17 _ [s433,s440] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h433,h440⟩

def s442 : S := (210944,[31,6121,8191,9343,24571,131071,210943],89)
theorem h442 : Closed CapacityOracle.transition s442 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s443 : S := (262112,[31,103,6121,8191,9343,49141],62)
theorem h443 : Closed CapacityOracle.transition s443 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

end CapacityFrontier
