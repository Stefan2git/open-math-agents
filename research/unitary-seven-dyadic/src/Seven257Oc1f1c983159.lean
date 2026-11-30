import Seven257Oracle
import Seven257Oc1f1c983157
import Seven257Oc1f1c983158

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s636 : S := (15392,[3,61,127,1531,15391],35)
theorem h636 : Closed CapacityOracle.transition s636 := by
  apply certify 18 _ [s632,s635] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h632,h635⟩

def s637 : S := (14208,[13,61,127,1531,14207],37)
theorem h637 : Closed CapacityOracle.transition s637 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s638 : S := (1532,[3,13,37,61,127,1531],30)
theorem h638 : Closed CapacityOracle.transition s638 := by
  apply certify 18 _ [s631,s636,s637] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h631,h636,h637⟩

def s639 : S := (1524,[13,37,61,383,1523],30)
theorem h639 : Closed CapacityOracle.transition s639 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end CapacityFrontier
