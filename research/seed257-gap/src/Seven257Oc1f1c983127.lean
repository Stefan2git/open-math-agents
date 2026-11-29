import Seven257Oracle
import Seven257Oc1f1c983122
import Seven257Oc1f1c983126

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s508 : S := (262112,[3,73,383,823,3967,8191,131071],64)
theorem h508 : Closed CapacityOracle.transition s508 := by
  apply certify 15 _ [s506] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h506

def s509 : S := (1048574,[3,73,383,823,126943,524287,1048447],78)
theorem h509 : Closed CapacityOracle.transition s509 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s510 : S := (126944,[3,73,383,823,3967,8191],47)
theorem h510 : Closed CapacityOracle.transition s510 := by
  apply certify 20 _ [s490,s508,s507] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h490,h508,h507⟩

def s511 : S := (120158,[3,73,383,823,3967,8191],47)
theorem h511 : Closed CapacityOracle.transition s511 := by
  apply certify 20 _ [s510,s509] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h510,h509⟩

end CapacityFrontier
