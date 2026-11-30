import Cap17LocalOracle
import Cap17O85037e3192
import Cap17O85037e3193

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s376 : S := (1664,[11,13,61,191,607],26)
theorem h376 : Closed Cap17Oracle.transition s376 := by
  apply certify 19 _ [s370,s373] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h370,h373⟩

def s377 : S := (488,[11,13,19,61,191],21)
theorem h377 : Closed Cap17Oracle.transition s377 := by
  apply certify 18 _ [s376,s374,s375] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h376,h374,h375⟩

def s378 : S := (192,[3,11,13,19,61],15)
theorem h378 : Closed Cap17Oracle.transition s378 := by
  apply certify 22 _ [s368,s369] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h368,h369⟩

def s379 : S := (2684,[3,13,151,2683],20)
theorem h379 : Closed Cap17Oracle.transition s379 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

end Cap17Nodes
