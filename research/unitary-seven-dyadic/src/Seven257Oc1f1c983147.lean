import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s588 : S := (749184,[3,13,1951,8191,9397,98047,131071,524287],91)
theorem h588 : Closed CapacityOracle.transition s588 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s589 : S := (225528,[3,13,1951,8191,9397,98047,131071],72)
theorem h589 : Closed CapacityOracle.transition s589 := by
  apply certify 15 _ [s588] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h588

def s590 : S := (98048,[3,13,1951,8191,9397,98047],55)
theorem h590 : Closed CapacityOracle.transition s590 := by
  apply certify 14 _ [s589] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h589

def s591 : S := (9398,[3,13,383,1951,8191,9397],47)
theorem h591 : Closed CapacityOracle.transition s591 := by
  apply certify 17 _ [s590] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h590

end CapacityFrontier
