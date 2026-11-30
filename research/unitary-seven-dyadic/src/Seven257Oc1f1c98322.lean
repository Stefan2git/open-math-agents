import Seven257Oracle
import Seven257Oc1f1c98320
import Seven257Oc1f1c98321

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s88 : S := (131072,[13,127,751,1951,4831,8191,24571,131071],84)
theorem h88 : Closed CapacityOracle.transition s88 := by
  apply certify 16 _ [s87] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h87

def s89 : S := (8192,[13,127,751,1951,4831,6143],52)
theorem h89 : Closed CapacityOracle.transition s89 := by
  apply certify 17 _ [s82,s81] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h82,h81⟩

def s90 : S := (524222,[13,6007,48767,131071,154591,249727,524221],99)
theorem h90 : Closed CapacityOracle.transition s90 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s91 : S := (154592,[1951,6007,8191,39623,131071,154591],82)
theorem h91 : Closed CapacityOracle.transition s91 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

end CapacityFrontier
