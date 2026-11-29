import Seven257Oracle
import Seven257Oc1f1c983108

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s436 : S := (262112,[31,73,6143,8191,12241,13183,131071],77)
theorem h436 : Closed CapacityOracle.transition s436 := by
  apply certify 19 _ [s435] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h435

def s437 : S := (16252862,[73,6143,12241,13183,131071,524287,2096893,8126431],122)
theorem h437 : Closed CapacityOracle.transition s437 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s438 : S := (1048448,[73,6143,12241,13183,131071,253951,524287,1048447],116)
theorem h438 : Closed CapacityOracle.transition s438 := by
  apply certify 17 _ [s437] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h437

def s439 : S := (391712,[73,6143,8191,12241,13183,131071,253951],90)
theorem h439 : Closed CapacityOracle.transition s439 := by
  apply certify 16 _ [s438] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h438

end CapacityFrontier
