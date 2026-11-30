import Seven257Oracle
import Seven257Oc1f1c98355
import Seven257Oc1f1c98357

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s232 : S := (131072,[47,61,103,4831,8191,49141],55)
theorem h232 : Closed CapacityOracle.transition s232 := by
  apply certify 16 _ [s223] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h223

def s233 : S := (49142,[47,61,103,4831,8191,49141],55)
theorem h233 : Closed CapacityOracle.transition s233 := by
  apply certify 14 _ [s232,s231] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h232,h231⟩

def s234 : S := (154592,[47,61,103,6143,16381,154591],58)
theorem h234 : Closed CapacityOracle.transition s234 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s235 : S := (524288,[47,61,4831,6143,16381,131071,210943,524287],100)
theorem h235 : Closed CapacityOracle.transition s235 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end CapacityFrontier
