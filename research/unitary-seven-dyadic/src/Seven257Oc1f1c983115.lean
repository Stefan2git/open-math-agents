import Seven257Oracle
import Seven257Oc1f1c983114

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s460 : S := (1572512,[73,3061,8191,126943,131071,210943,524287,1572511],118)
theorem h460 : Closed CapacityOracle.transition s460 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s461 : S := (149504,[73,103,3061,8191,49141,126943,131071],83)
theorem h461 : Closed CapacityOracle.transition s461 := by
  apply certify 17 _ [s459,s460] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h459,h460⟩

def s462 : S := (126944,[73,103,3061,8191,49141,126943],66)
theorem h462 : Closed CapacityOracle.transition s462 := by
  apply certify 18 _ [s461] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h461

def s463 : S := (16382,[73,103,3061,3967,6143,16381],59)
theorem h463 : Closed CapacityOracle.transition s463 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

end CapacityFrontier
