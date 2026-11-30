import Cap17LocalOracle
import Cap17O85037e3192

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s372 : S := (63128,[11,13,191,607,8191,15607],47)
theorem h372 : Closed Cap17Oracle.transition s372 := by
  apply certify 21 _ [s371] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h371

def s373 : S := (15608,[11,13,191,607,8191,15607],47)
theorem h373 : Closed Cap17Oracle.transition s373 := by
  apply certify 18 _ [s372] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h372

def s374 : S := (268928,[11,61,191,607,1663,8191],46)
theorem h374 : Closed Cap17Oracle.transition s374 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s375 : S := (524222,[11,61,191,607,1663,262111],51)
theorem h375 : Closed Cap17Oracle.transition s375 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

end Cap17Nodes
