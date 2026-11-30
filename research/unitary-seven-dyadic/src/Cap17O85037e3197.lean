import Cap17LocalOracle
import Cap17O85037e3194
import Cap17O85037e3195
import Cap17O85037e3196

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s388 : S := (1952,[3,11,13,61,151],18)
theorem h388 : Closed Cap17Oracle.transition s388 := by
  apply certify 19 _ [s379,s380] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h379,h380⟩

def s389 : S := (1812,[3,11,13,61,151],18)
theorem h389 : Closed Cap17Oracle.transition s389 := by
  apply certify 22 _ [s388,s387,s386] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h388,h387,h386⟩

def s390 : S := (106304,[11,61,151,1663,16381,24571],52)
theorem h390 : Closed Cap17Oracle.transition s390 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s391 : S := (6144,[3,11,61,1663,4831],30)
theorem h391 : Closed Cap17Oracle.transition s391 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

end Cap17Nodes
