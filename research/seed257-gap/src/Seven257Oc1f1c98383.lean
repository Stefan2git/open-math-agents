import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s332 : S := (1270532,[3,18541,63487,131071,524287,1048447,1270531],104)
theorem h332 : Closed CapacityOracle.transition s332 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s333 : S := (67108352,[3,191,1663,18541,63487,1048573,2096893,67108351],113)
theorem h333 : Closed CapacityOracle.transition s333 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s334 : S := (2096894,[3,191,1663,18541,63487,131071,1048573,2096893],104)
theorem h334 : Closed CapacityOracle.transition s334 := by
  apply certify 14 _ [s333] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h333

def s335 : S := (1048574,[3,191,1663,18541,63487,131071,524287,1048447],102)
theorem h335 : Closed CapacityOracle.transition s335 := by
  apply certify 21 _ [s332] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h332

end CapacityFrontier
