import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s656 : S := (196584,[3,37,61,823,8191,24571],46)
theorem h656 : Closed CapacityOracle.transition s656 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s657 : S := (4194272,[3,61,24571,524287,2096893,3897721,4194271],102)
theorem h657 : Closed CapacityOracle.transition s657 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s658 : S := (1948862,[3,61,24571,131071,1048447,1048573,1948861],96)
theorem h658 : Closed CapacityOracle.transition s658 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s659 : S := (1048574,[3,61,24571,131071,524287,974431,1048447],94)
theorem h659 : Closed CapacityOracle.transition s659 := by
  apply certify 19 _ [s657] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h657

end CapacityFrontier
