import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s592 : S := (7104,[13,127,383,1951,7103],39)
theorem h592 : Closed CapacityOracle.transition s592 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s593 : S := (75182,[13,383,1951,24571,75181],50)
theorem h593 : Closed CapacityOracle.transition s593 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s594 : S := (15608,[13,37,127,383,1951,6143],44)
theorem h594 : Closed CapacityOracle.transition s594 := by
  apply certify 19 _ [s593] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h593

def s595 : S := (6144,[13,37,127,383,1951,6143],44)
theorem h595 : Closed CapacityOracle.transition s595 := by
  apply certify 23 _ [s594] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h594

end CapacityFrontier
