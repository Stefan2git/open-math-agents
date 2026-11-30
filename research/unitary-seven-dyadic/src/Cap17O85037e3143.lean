import Cap17LocalOracle
import Cap17O85037e3140

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s172 : S := (195968,[103,1531,1951,5503,8191,40063,131071],82)
theorem h172 : Closed Cap17Oracle.transition s172 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

def s173 : S := (8192,[103,313,1531,1951,5503,8191],58)
theorem h173 : Closed Cap17Oracle.transition s173 := by
  apply certify 17 _ [s172] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h172

def s174 : S := (1952,[43,103,313,1531,1951],38)
theorem h174 : Closed Cap17Oracle.transition s174 := by
  apply certify 20 _ [s173] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h173

def s175 : S := (384,[3,43,61,103,313],24)
theorem h175 : Closed Cap17Oracle.transition s175 := by
  apply certify 21 _ [s161] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h161

end Cap17Nodes
