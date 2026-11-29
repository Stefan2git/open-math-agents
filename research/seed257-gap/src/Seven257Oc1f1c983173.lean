import Seven257Oracle
import Seven257Oc1f1c983171
import Seven257Oc1f1c983172

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s692 : S := (6008,[13,37,751,991,3061],36)
theorem h692 : Closed CapacityOracle.transition s692 := by
  apply certify 20 _ [s690,s691] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h690,h691⟩

def s693 : S := (992,[13,31,37,383,751],28)
theorem h693 : Closed CapacityOracle.transition s693 := by
  apply certify 22 _ [s685] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h685

def s694 : S := (282,[3,13,31,37,47],17)
theorem h694 : Closed CapacityOracle.transition s694 := by
  apply certify 30 _ [s693,s692] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h693,h692⟩

def s695 : S := (7928,[13,37,47,191,991],28)
theorem h695 : Closed CapacityOracle.transition s695 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

end CapacityFrontier
