import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s120 : S := (6152192,[127,1663,8191,115931,499711,1048573,4194271,6152191],127)
theorem h120 : Closed CapacityOracle.transition s120 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s121 : S := (4194272,[127,751,1663,115931,499711,524287,1048447,4194271],120)
theorem h121 : Closed CapacityOracle.transition s121 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

def s122 : S := (1048448,[127,751,1663,115931,131071,499711,524287,1048447],115)
theorem h122 : Closed CapacityOracle.transition s122 := by
  apply certify 14 _ [s121] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h121

def s123 : S := (499712,[61,127,751,1663,8191,115931,131071],76)
theorem h123 : Closed CapacityOracle.transition s123 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

end CapacityFrontier
