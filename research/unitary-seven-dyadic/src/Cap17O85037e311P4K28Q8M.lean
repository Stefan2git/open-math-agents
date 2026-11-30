import Cap17LocalOracle
import Cap17O85037e311P4K28Q6M
import Cap17O85037e311P4K28Q7M

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e311P4K28Q8 : S := (6428672,[43,73,127,223,24481,262111,524287,1994623,4194271],117)
theorem hCap17O85037e311P4K28Q8 : Closed Cap17Oracle.transition sCap17O85037e311P4K28Q8 := by
  apply certify 8 _ [sCap17O85037e311P4K28Q6,sCap17O85037e311P4K28Q7] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨hCap17O85037e311P4K28Q6,hCap17O85037e311P4K28Q7⟩
end Cap17Nodes
