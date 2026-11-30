import Cap17LocalOracle
import Cap17O85037e3170

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s284 : S := (699008,[43,47,79,127,991,131071,210943,524287],84)
theorem h284 : Closed Cap17Oracle.transition s284 := by
  apply certify 19 _ [s283] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h283

def s285 : S := (210944,[43,47,79,103,127,991,131071],54)
theorem h285 : Closed Cap17Oracle.transition s285 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s286 : S := (131072,[43,47,79,103,127,991,131071],54)
theorem h286 : Closed Cap17Oracle.transition s286 := by
  apply certify 13 _ [s285,s284] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h285,h284⟩

def s287 : S := (128,[31,43,47,79,103,127],32)
theorem h287 : Closed Cap17Oracle.transition s287 := by
  apply certify 13 _ [s286] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h286

end Cap17Nodes
