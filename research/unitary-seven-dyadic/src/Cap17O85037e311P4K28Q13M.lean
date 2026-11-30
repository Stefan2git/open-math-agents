import Cap17LocalOracle
import Cap17O85037e311P4K28Q0M
import Cap17O85037e311P4K28Q12M
import Cap17O85037e311P4K28Q5M

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e311P4K28Q13 : S := (149504,[43,73,127,223,8191,15583,24481,131071],81)
theorem hCap17O85037e311P4K28Q13 : Closed Cap17Oracle.transition sCap17O85037e311P4K28Q13 := by
  apply certify 8 _ [sCap17O85037e311P4K28Q0,sCap17O85037e311P4K28Q5,sCap17O85037e311P4K28Q12] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨hCap17O85037e311P4K28Q0,hCap17O85037e311P4K28Q5,hCap17O85037e311P4K28Q12⟩
end Cap17Nodes
