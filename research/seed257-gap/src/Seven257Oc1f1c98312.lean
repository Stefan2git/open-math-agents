import Seven257Oracle
import Seven257Oc1f1c98311

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s48 : S := (573764,[61,127,1663,8191,19423,131071,524287,573763],102)
theorem h48 : Closed CapacityOracle.transition s48 := by
  apply certify 18 _ [s47] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h47

def s49 : S := (1689608,[127,191,751,1663,19423,131071,499711,524287,1048447],120)
theorem h49 : Closed CapacityOracle.transition s49 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s50 : S := (1048448,[127,191,751,1663,8191,19423,131071,499711,524287],113)
theorem h50 : Closed CapacityOracle.transition s50 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

def s51 : S := (499712,[127,191,751,1663,8191,19423,131071,499711],94)
theorem h51 : Closed CapacityOracle.transition s51 := by
  apply certify 19 _ [s50,s49] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h50,h49⟩

end CapacityFrontier
