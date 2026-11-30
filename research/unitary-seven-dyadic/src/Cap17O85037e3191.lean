import Cap17LocalOracle
import Cap17O85037e3190

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s364 : S := (6122,[11,13,487,607,3061],33)
theorem h364 : Closed Cap17Oracle.transition s364 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

def s365 : S := (1214,[11,13,383,487,607],30)
theorem h365 : Closed Cap17Oracle.transition s365 := by
  apply certify 21 _ [s364,s363,s362] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h364,h363,h362⟩

def s366 : S := (15584,[19,1531,8191,9133,15583],51)
theorem h366 : Closed Cap17Oracle.transition s366 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s367 : S := (488,[11,13,19,61,383],22)
theorem h367 : Closed Cap17Oracle.transition s367 := by
  apply certify 24 _ [s360] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h360

end Cap17Nodes
