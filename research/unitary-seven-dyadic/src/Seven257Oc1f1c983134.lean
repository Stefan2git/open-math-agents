import Seven257Oracle
import Seven257Oc1f1c983133

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s536 : S := (131072,[3,13,127,487,887,16381,131071],58)
theorem h536 : Closed CapacityOracle.transition s536 := by
  apply certify 19 _ [s534,s535] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h534,h535⟩

def s537 : S := (524222,[3,13,127,887,15583,524221],51)
theorem h537 : Closed CapacityOracle.transition s537 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s538 : S := (262112,[3,13,127,887,8191,15583],45)
theorem h538 : Closed CapacityOracle.transition s538 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

def s539 : S := (131072,[3,13,127,887,8191,15583,131071],62)
theorem h539 : Closed CapacityOracle.transition s539 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

end CapacityFrontier
