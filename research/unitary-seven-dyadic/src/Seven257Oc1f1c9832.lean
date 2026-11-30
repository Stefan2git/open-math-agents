import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s8 : S := (54493184,[127,1213,1663,24481,131071,499423,524287,2096893,6152191],137)
theorem h8 : Closed CapacityOracle.transition s8 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s9 : S := (6152192,[127,1213,1663,24481,131071,499423,524287,2096893,6152191],137)
theorem h9 : Closed CapacityOracle.transition s9 := by
  apply certify 14 _ [s8] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h8

def s10 : S := (2096894,[127,751,1213,1663,24481,131071,499423,524287,1048447],123)
theorem h10 : Closed CapacityOracle.transition s10 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s11 : S := (1048448,[127,751,1213,1663,8191,24481,131071,499423,524287],116)
theorem h11 : Closed CapacityOracle.transition s11 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

end CapacityFrontier
