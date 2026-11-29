import Seven257Oracle
import Seven257Oc1f1c983120
import Seven257Oc1f1c983121
import Seven257Oc1f1c983122
import Seven257Oc1f1c983127

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s512 : S := (7934,[3,73,383,823,3967],34)
theorem h512 : Closed CapacityOracle.transition s512 := by
  apply certify 19 _ [s511] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h511

def s513 : S := (3968,[3,31,73,383,823],27)
theorem h513 : Closed CapacityOracle.transition s513 := by
  apply certify 21 _ [s489] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h489

def s514 : S := (824,[3,31,73,103,383],24)
theorem h514 : Closed CapacityOracle.transition s514 := by
  apply certify 18 _ [s484,s483] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h484,h483⟩

def s515 : S := (9344,[103,383,743,8191,9343],47)
theorem h515 : Closed CapacityOracle.transition s515 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

end CapacityFrontier
