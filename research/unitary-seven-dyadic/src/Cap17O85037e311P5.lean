import Cap17LocalOracle
import Cap17O85037e311P4

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s5 : S := (24482,[43,73,127,223,8191,15583,24481],64)
theorem h5 : Closed Cap17Oracle.transition s5 := by
  apply certify 18 _ [s4] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h4

end Cap17Nodes
