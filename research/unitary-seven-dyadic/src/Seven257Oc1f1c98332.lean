import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s128 : S := (262112,[61,127,1663,9011,154591,262111],68)
theorem h128 : Closed CapacityOracle.transition s128 := by
  apply certify 12 _ [] (by decide +kernel)
  simp

def s129 : S := (576704,[127,1663,4831,8191,131071,499711,524287,576703],113)
theorem h129 : Closed CapacityOracle.transition s129 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s130 : S := (262112,[61,127,1663,4831,8191,9011,131071],75)
theorem h130 : Closed CapacityOracle.transition s130 := by
  apply certify 19 _ [s129] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h129

def s131 : S := (131072,[61,127,1663,4831,8191,9011,131071],75)
theorem h131 : Closed CapacityOracle.transition s131 := by
  apply certify 16 _ [s130] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h130

end CapacityFrontier
