import Cap17LocalOracle
import Cap17O85037e3110
import Cap17O85037e31100
import Cap17O85037e31101
import Cap17O85037e31102
import Cap17O85037e3115
import Cap17O85037e3116
import Cap17O85037e3174
import Cap17O85037e3175
import Cap17O85037e3194
import Cap17O85037e3198

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s412 : S := (1482,[3,13,19,31,43],16)
theorem h412 : Closed Cap17Oracle.transition s412 := by
  apply certify 22 _ [s403,s405,s409,s411] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h403,h405,h409,h411⟩

def s413 : S := (32,[3,11,13,19,31],14)
theorem h413 : Closed Cap17Oracle.transition s413 := by
  apply certify 24 _ [s394,s378,s377,s393,s401,s412] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h394,h378,h377,h393,h401,h412⟩

def s414 : S := (20,[3,5,11,13],7)
theorem h414 : Closed Cap17Oracle.transition s414 := by
  apply certify 26 _ [s301,s299,s300] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h301,h299,h300⟩

def s415 : S := (14,[3,5,7,11],6)
theorem h415 : Closed Cap17Oracle.transition s415 := by
  apply certify 21 _ [s41,s63,s62,s64] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h41,h63,h62,h64⟩

end Cap17Nodes
