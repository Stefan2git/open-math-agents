import Seven257Oracle
import Seven257Oc1f1c983113

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s456 : S := (9344,[3,73,103,3061,7933,8191],48)
theorem h456 : Closed CapacityOracle.transition s456 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s457 : S := (7934,[3,73,103,3061,7933],35)
theorem h457 : Closed CapacityOracle.transition s457 := by
  apply certify 19 _ [s456,s455] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h456,h455⟩

def s458 : S := (210944,[103,3061,3967,8191,49141,131071,149503],89)
theorem h458 : Closed CapacityOracle.transition s458 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s459 : S := (240608,[73,103,3061,8191,49141,126943,131071],83)
theorem h459 : Closed CapacityOracle.transition s459 := by
  apply certify 23 _ [] (by decide +kernel)
  simp

end CapacityFrontier
