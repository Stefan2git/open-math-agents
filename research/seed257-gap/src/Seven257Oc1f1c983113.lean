import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s452 : S := (896928,[3,103,3061,7933,8191,9343,131071,524287],91)
theorem h452 : Closed CapacityOracle.transition s452 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s453 : S := (786432,[103,3061,7933,8191,9343,131071,524287,786431],109)
theorem h453 : Closed CapacityOracle.transition s453 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s454 : S := (262112,[3,103,3061,7933,8191,9343,131071],72)
theorem h454 : Closed CapacityOracle.transition s454 := by
  apply certify 18 _ [s452,s453] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h452,h453⟩

def s455 : S := (131072,[3,103,3061,7933,8191,9343,131071],72)
theorem h455 : Closed CapacityOracle.transition s455 := by
  apply certify 22 _ [s454] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h454

end CapacityFrontier
