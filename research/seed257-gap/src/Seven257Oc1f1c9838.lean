import Seven257Oracle
import Seven257Oc1f1c9834

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s32 : S := (488,[13,19,47,61,127,383],31)
theorem h32 : Closed CapacityOracle.transition s32 := by
  apply certify 27 _ [s16,s18] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h16,h18⟩

def s33 : S := (1214,[13,127,487,607,1123],35)
theorem h33 : Closed CapacityOracle.transition s33 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s34 : S := (282,[13,19,61,127,281],25)
theorem h34 : Closed CapacityOracle.transition s34 := by
  apply certify 23 _ [s33] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h33

def s35 : S := (908,[13,127,487,751,907],35)
theorem h35 : Closed CapacityOracle.transition s35 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

end CapacityFrontier
