import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s604 : S := (4811648,[3,61,1663,37591,262111,524287,1568767,4194271],109)
theorem h604 : Closed CapacityOracle.transition s604 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s605 : S := (3405824,[3,61,1663,37591,131071,262111,524287,1568767],104)
theorem h605 : Closed CapacityOracle.transition s605 := by
  apply certify 18 _ [s604] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h604

def s606 : S := (3145722,[3,61,1663,37591,131071,262111,524287,1568767],104)
theorem h606 : Closed CapacityOracle.transition s606 := by
  apply certify 16 _ [s605] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h605

def s607 : S := (1495232,[3,61,383,1663,37591,131071,262111,524287],92)
theorem h607 : Closed CapacityOracle.transition s607 := by
  apply certify 13 _ [s606] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h606

end CapacityFrontier
