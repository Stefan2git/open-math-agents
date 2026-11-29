import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s156 : S := (262112,[13,47,127,151,487,24571,262111],61)
theorem h156 : Closed CapacityOracle.transition s156 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

def s157 : S := (147074,[13,47,127,151,487,8191,24571],56)
theorem h157 : Closed CapacityOracle.transition s157 := by
  apply certify 14 _ [s156] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h156

def s158 : S := (625664,[13,47,127,151,487,8191,24571,131071],73)
theorem h158 : Closed CapacityOracle.transition s158 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s159 : S := (8192,[13,47,127,151,487,6143],41)
theorem h159 : Closed CapacityOracle.transition s159 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

end CapacityFrontier
