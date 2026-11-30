import Cap17LocalOracle
import Cap17O85037e3172
import Cap17O85037e3173

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s296 : S := (488,[13,43,47,79,487],26)
theorem h296 : Closed Cap17Oracle.transition s296 := by
  apply certify 19 _ [s295] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h295

def s297 : S := (48,[5,13,31,43,47],18)
theorem h297 : Closed Cap17Oracle.transition s297 := by
  apply certify 20 _ [s288,s290,s294,s296] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h288,h290,h294,h296⟩

def s298 : S := (210944,[29,103,127,5503,7933,16381,131071],71)
theorem h298 : Closed Cap17Oracle.transition s298 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s299 : S := (14732,[29,103,127,5503,7933,8191],53)
theorem h299 : Closed Cap17Oracle.transition s299 := by
  apply certify 19 _ [s298] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h298

end Cap17Nodes
