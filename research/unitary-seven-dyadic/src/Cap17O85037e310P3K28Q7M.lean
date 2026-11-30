import Cap17LocalOracle
import Cap17O85037e310P3K28Q4M
import Cap17O85037e310P3K28Q5M
import Cap17O85037e310P3K28Q6M

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P3K28Q7 : S := (8334848,[43,73,127,223,15583,24481,131071,262111,1048573],106)
theorem hCap17O85037e310P3K28Q7 : Closed Cap17Oracle.transition sCap17O85037e310P3K28Q7 := by
  apply certify 7 _ [sCap17O85037e310P3K28Q5,sCap17O85037e310P3K28Q4,sCap17O85037e310P3K28Q6] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨hCap17O85037e310P3K28Q5,hCap17O85037e310P3K28Q4,hCap17O85037e310P3K28Q6⟩
end Cap17Nodes
