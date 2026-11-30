import Cap17LocalOracle
import Cap17O85037e311P4K28Q2M
import Cap17O85037e311P4K28Q3M

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e311P4K28Q4 : S := (1048448,[73,127,15583,24481,131071,306847,524287,1048447],112)
theorem hCap17O85037e311P4K28Q4 : Closed Cap17Oracle.transition sCap17O85037e311P4K28Q4 := by
  apply certify 8 _ [sCap17O85037e311P4K28Q2,sCap17O85037e311P4K28Q3] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨hCap17O85037e311P4K28Q2,hCap17O85037e311P4K28Q3⟩
end Cap17Nodes
