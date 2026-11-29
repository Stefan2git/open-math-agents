import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s640 : S := (48768,[37,61,311,8191,48767],44)
theorem h640 : Closed CapacityOracle.transition s640 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s641 : S := (2096894,[3,311,37591,131071,499711,524287,1048447],96)
theorem h641 : Closed CapacityOracle.transition s641 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s642 : S := (499712,[3,311,8191,37591,131071,499711],70)
theorem h642 : Closed CapacityOracle.transition s642 := by
  apply certify 19 _ [s641] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h641

def s643 : S := (262112,[3,61,311,8191,37591,131071],57)
theorem h643 : Closed CapacityOracle.transition s643 := by
  apply certify 21 _ [s642] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h642

end CapacityFrontier
