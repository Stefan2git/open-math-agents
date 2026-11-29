import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s624 : S := (50200574,[3,37,127,1663,31231,131071,2096893,25100287],98)
theorem h624 : Closed CapacityOracle.transition s624 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s625 : S := (25100288,[3,37,127,1663,31231,131071,2096893,25100287],98)
theorem h625 : Closed CapacityOracle.transition s625 := by
  apply certify 22 _ [s624] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h624

def s626 : S := (2096894,[3,37,127,383,1663,31231,131071,1048447],81)
theorem h626 : Closed CapacityOracle.transition s626 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s627 : S := (749544,[3,37,127,383,1663,8191,31231,131071],74)
theorem h627 : Closed CapacityOracle.transition s627 := by
  apply certify 19 _ [s626,s625] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h626,h625⟩

end CapacityFrontier
