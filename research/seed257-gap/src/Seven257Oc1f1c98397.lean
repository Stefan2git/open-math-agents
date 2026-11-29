import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s388 : S := (97452032,[13,73,127,191,1487,8191,131071,1048573],81)
theorem h388 : Closed CapacityOracle.transition s388 := by
  apply certify 12 _ [] (by decide +kernel)
  simp

def s389 : S := (1048448,[13,73,127,191,1487,131071,524287,1048447],87)
theorem h389 : Closed CapacityOracle.transition s389 := by
  apply certify 12 _ [] (by decide +kernel)
  simp

def s390 : S := (388112,[13,73,127,191,1487,8191,131071],61)
theorem h390 : Closed CapacityOracle.transition s390 := by
  apply certify 15 _ [s388,s389] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h388,h389⟩

def s391 : S := (8192,[13,73,127,191,1487,8191],44)
theorem h391 : Closed CapacityOracle.transition s391 := by
  apply certify 15 _ [s390] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h390

end CapacityFrontier
