import Cap17LocalOracle
import Cap17O85037e3189
import Cap17O85037e3197

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s392 : S := (1664,[3,11,61,151,1663],25)
theorem h392 : Closed Cap17Oracle.transition s392 := by
  apply certify 23 _ [s390,s391] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h390,h391⟩

def s393 : S := (152,[3,11,13,61,151],18)
theorem h393 : Closed Cap17Oracle.transition s393 := by
  apply certify 21 _ [s389,s392] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h389,h392⟩

def s394 : S := (62,[3,11,13,19,31],14)
theorem h394 : Closed Cap17Oracle.transition s394 := by
  apply certify 24 _ [s358] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h358

def s395 : S := (2288,[11,13,19,751,991],27)
theorem h395 : Closed Cap17Oracle.transition s395 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end Cap17Nodes
