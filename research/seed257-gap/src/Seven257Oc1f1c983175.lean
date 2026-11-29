import Seven257Oracle
import Seven257Oc1f1c983174

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s700 : S := (824,[31,67,127,631,823],33)
theorem h700 : Closed CapacityOracle.transition s700 := by
  apply certify 26 _ [] (by decide +kernel)
  simp

def s701 : S := (128,[31,67,79,103],20)
theorem h701 : Closed CapacityOracle.transition s701 := by
  apply certify 22 _ [s698,s699] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h698,h699⟩

def s702 : S := (1664,[61,127,313,1087,1663],38)
theorem h702 : Closed CapacityOracle.transition s702 := by
  apply certify 23 _ [] (by decide +kernel)
  simp

def s703 : S := (158,[13,17,61,127,157],24)
theorem h703 : Closed CapacityOracle.transition s703 := by
  apply certify 21 _ [s702] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h702

end CapacityFrontier
