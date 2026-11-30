import Cap17LocalOracle
import Cap17O85037e3176
import Cap17O85037e3188

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s356 : S := (228,[3,11,19,31,103,127],24)
theorem h356 : Closed Cap17Oracle.transition s356 := by
  apply certify 16 _ [s353,s355] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h353,h355⟩

def s357 : S := (192,[11,19,31,103,127,191],30)
theorem h357 : Closed Cap17Oracle.transition s357 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s358 : S := (104,[3,11,19,31,103],17)
theorem h358 : Closed Cap17Oracle.transition s358 := by
  apply certify 22 _ [s307,s356,s357] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h307,h356,h357⟩

def s359 : S := (3062,[571,607,1531,1951],36)
theorem h359 : Closed Cap17Oracle.transition s359 := by
  apply certify 25 _ [] (by decide +kernel)
  simp

end Cap17Nodes
