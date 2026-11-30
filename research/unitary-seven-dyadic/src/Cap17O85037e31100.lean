import Cap17LocalOracle
import Cap17O85037e3198
import Cap17O85037e3199

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s400 : S := (608,[11,13,31,47,607],23)
theorem h400 : Closed Cap17Oracle.transition s400 := by
  apply certify 19 _ [s396,s398,s399] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h396,h398,h399⟩

def s401 : S := (48,[11,13,19,31,47],18)
theorem h401 : Closed Cap17Oracle.transition s401 := by
  apply certify 23 _ [s395,s400] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h395,h400⟩

def s402 : S := (7934,[13,19,5503,6143,7933],42)
theorem h402 : Closed Cap17Oracle.transition s402 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s403 : S := (2964,[3,13,19,31,43],16)
theorem h403 : Closed Cap17Oracle.transition s403 := by
  apply certify 25 _ [s402] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h402

end Cap17Nodes
