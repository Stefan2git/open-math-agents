import Cap17LocalOracle
import Cap17O85037e31103
import Cap17O85037e3176

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s416 : S := (3,[3,3,3],0)
theorem h416 : Closed Cap17Oracle.transition s416 := by
  apply certify 20 _ [s415,s414,s305,s304,s413] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h415,h414,h305,h304,h413⟩

end Cap17Nodes
