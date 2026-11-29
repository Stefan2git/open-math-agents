import Seven257Oracle
import Seven257Oc1f1c98355
import Seven257Oc1f1c98358

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s236 : S := (4194272,[47,61,103,6143,16381,154591,4194271],80)
theorem h236 : Closed CapacityOracle.transition s236 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s237 : S := (154592,[47,61,103,4831,6143,16381,131071],70)
theorem h237 : Closed CapacityOracle.transition s237 := by
  apply certify 20 _ [s235] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h235

def s238 : S := (8192,[47,61,103,4831,6143,8191],52)
theorem h238 : Closed CapacityOracle.transition s238 := by
  apply certify 17 _ [s220,s233,s234,s237,s236] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h220,h233,h234,h237,h236⟩

def s239 : S := (262112,[47,61,79087,131071,154591,262111],76)
theorem h239 : Closed CapacityOracle.transition s239 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

end CapacityFrontier
