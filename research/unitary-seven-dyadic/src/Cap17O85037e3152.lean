import Cap17LocalOracle
import Cap17O85037e3147
import Cap17O85037e3148
import Cap17O85037e3150
import Cap17O85037e3151

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s208 : S := (3062,[43,103,127,631,1951,3061],47)
theorem h208 : Closed Cap17Oracle.transition s208 := by
  apply certify 15 _ [s207] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h207

def s209 : S := (1952,[43,61,103,127,631,1531],41)
theorem h209 : Closed Cap17Oracle.transition s209 := by
  apply certify 23 _ [s195,s190,s194] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h195,h190,h194⟩

def s210 : S := (632,[43,61,103,127,383,631],39)
theorem h210 : Closed Cap17Oracle.transition s210 := by
  apply certify 24 _ [s209,s203,s202,s201,s200,s208] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h209,h203,h202,h201,h200,h208⟩

def s211 : S := (10112,[79,103,127,487,1531,5503,8191],61)
theorem h211 : Closed Cap17Oracle.transition s211 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

end Cap17Nodes
