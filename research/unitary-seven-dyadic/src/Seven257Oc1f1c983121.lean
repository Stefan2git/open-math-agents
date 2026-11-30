import Seven257Oracle
import Seven257Oc1f1c983119
import Seven257Oc1f1c983120

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s484 : S := (992,[3,31,73,103,383],24)
theorem h484 : Closed CapacityOracle.transition s484 := by
  apply certify 19 _ [s481,s480,s479,s478] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h481,h480,h479,h478⟩

def s485 : S := (98048,[73,823,8191,49141,63487,98047],73)
theorem h485 : Closed CapacityOracle.transition s485 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s486 : S := (49142,[31,73,383,823,8191,49141],54)
theorem h486 : Closed CapacityOracle.transition s486 := by
  apply certify 19 _ [s485] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h485

def s487 : S := (131072,[73,823,8191,47491,49141,131071],73)
theorem h487 : Closed CapacityOracle.transition s487 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

end CapacityFrontier
