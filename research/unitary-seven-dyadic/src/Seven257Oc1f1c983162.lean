import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s648 : S := (49142,[61,887,8191,13183,49141],54)
theorem h648 : Closed CapacityOracle.transition s648 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s649 : S := (13184,[61,887,6143,8191,13183],51)
theorem h649 : Closed CapacityOracle.transition s649 := by
  apply certify 15 _ [s648] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h648

def s650 : S := (4944,[61,887,4943],24)
theorem h650 : Closed CapacityOracle.transition s650 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s651 : S := (79104,[3,61,103,3547,8191],35)
theorem h651 : Closed CapacityOracle.transition s651 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

end CapacityFrontier
