import Seven257Oracle
import Seven257Oc1f1c983164
import Seven257Oc1f1c983167

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s672 : S := (374784,[37,823,8191,24571,131071,374783],74)
theorem h672 : Closed CapacityOracle.transition s672 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s673 : S := (786272,[3,37,61,823,131071,262111,786271],73)
theorem h673 : Closed CapacityOracle.transition s673 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s674 : S := (262112,[3,37,61,823,8191,24571,131071],63)
theorem h674 : Closed CapacityOracle.transition s674 := by
  apply certify 22 _ [s668,s671,s670,s672] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h668,h671,h670,h672⟩

def s675 : S := (24572,[3,37,61,823,8191,24571],46)
theorem h675 : Closed CapacityOracle.transition s675 := by
  apply certify 20 _ [s656,s674,s673] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h656,h674,h673⟩

end CapacityFrontier
