import Cap17LocalOracle
import Cap17O85037e3195

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s384 : S := (9662,[11,13,1951,4831,6143],39)
theorem h384 : Closed Cap17Oracle.transition s384 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s385 : S := (6144,[3,11,13,1951,4831],28)
theorem h385 : Closed Cap17Oracle.transition s385 := by
  apply certify 18 _ [s383] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h383

def s386 : S := (231872,[11,13,8191,15607,131071,231871],65)
theorem h386 : Closed Cap17Oracle.transition s386 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s387 : S := (3624,[3,11,13,151,1951],23)
theorem h387 : Closed Cap17Oracle.transition s387 := by
  apply certify 20 _ [s382,s385,s384] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h382,h385,h384⟩

end Cap17Nodes
