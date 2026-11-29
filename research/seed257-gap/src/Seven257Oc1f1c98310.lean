import Seven257Oracle
import Seven257Oc1f1c9839

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s40 : S := (776222,[61,751,1663,8191,155383,388111,524287],90)
theorem h40 : Closed CapacityOracle.transition s40 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s41 : S := (388112,[61,751,1663,8191,155383,388111],71)
theorem h41 : Closed CapacityOracle.transition s41 := by
  apply certify 18 _ [s40,s39] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h40,h39⟩

def s42 : S := (388112,[61,127,191,751,1663,155383,262111],72)
theorem h42 : Closed CapacityOracle.transition s42 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s43 : S := (190754,[61,127,191,751,1663,8191,155383],67)
theorem h43 : Closed CapacityOracle.transition s43 := by
  apply certify 17 _ [s41,s42] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h41,h42⟩

end CapacityFrontier
