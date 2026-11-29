import Seven257Oracle
import Seven257Oc1f1c983136

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s548 : S := (131072,[13,127,1951,8191,10627,131071],61)
theorem h548 : Closed CapacityOracle.transition s548 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

def s549 : S := (2928,[3,61,127,443,1663],30)
theorem h549 : Closed CapacityOracle.transition s549 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s550 : S := (2658,[61,127,1663,2657],31)
theorem h550 : Closed CapacityOracle.transition s550 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s551 : S := (1664,[3,13,61,127,443],23)
theorem h551 : Closed CapacityOracle.transition s551 := by
  apply certify 17 _ [s547,s546,s548] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h547,h546,h548⟩

end CapacityFrontier
