import Seven257Oracle
import Seven257Oc1f1c9837
import Seven257Oc1f1c9838

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s72 : S := (192,[3,13,19,47,61,127],24)
theorem h72 : Closed CapacityOracle.transition s72 := by
  apply certify 25 _ [s32,s31,s34,s35] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h32,h31,h34,h35⟩

def s73 : S := (194912,[47,1663,1951,6091,8191,9661,131071],79)
theorem h73 : Closed CapacityOracle.transition s73 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s74 : S := (9662,[47,1663,1951,6091,8191,9661],62)
theorem h74 : Closed CapacityOracle.transition s74 := by
  apply certify 15 _ [s73] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h73

def s75 : S := (499712,[61,4831,6007,24571,26407,131071,262111],91)
theorem h75 : Closed CapacityOracle.transition s75 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

end CapacityFrontier
