import Cap17LocalOracle
import Cap17O85037e311P4K28Q4M

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e311P4K28Q5 : S := (306848,[73,127,8191,15583,24481,131071,306847],86)
theorem hCap17O85037e311P4K28Q5 : Closed Cap17Oracle.transition sCap17O85037e311P4K28Q5 := by
  apply certify 7 _ [sCap17O85037e311P4K28Q4] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact hCap17O85037e311P4K28Q4
end Cap17Nodes
