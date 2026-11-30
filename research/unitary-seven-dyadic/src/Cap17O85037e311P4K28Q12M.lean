import Cap17LocalOracle
import Cap17O85037e310
import Cap17O85037e311P4K28Q11M
import Cap17O85037e311P4K28Q9M

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e311P4K28Q12 : S := (262112,[43,73,127,223,15583,24481,131071,262111],86)
theorem hCap17O85037e311P4K28Q12 : Closed Cap17Oracle.transition sCap17O85037e311P4K28Q12 := by
  apply certify 8 _ [sCap17O85037e311P4K28Q9,s3,sCap17O85037e311P4K28Q11] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨hCap17O85037e311P4K28Q9,h3,hCap17O85037e311P4K28Q11⟩
end Cap17Nodes
