import Cap17LocalOracle
import Cap17O85037e310P0
import Cap17O85037e310P1K28Q3M
import Cap17O85037e310P1K28Q4M
import Cap17O85037e310P1K28Q5M
import Cap17O85037e310P1K28Q6M

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P1K28Q7 : S := (74168,[43,73,127,223,487,16381,24481],60)
theorem hCap17O85037e310P1K28Q7 : Closed Cap17Oracle.transition sCap17O85037e310P1K28Q7 := by
  apply certify 9 _ [s0,sCap17O85037e310P1K28Q3,sCap17O85037e310P1K28Q5,sCap17O85037e310P1K28Q4,sCap17O85037e310P1K28Q6] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h0,hCap17O85037e310P1K28Q3,hCap17O85037e310P1K28Q5,hCap17O85037e310P1K28Q4,hCap17O85037e310P1K28Q6⟩
end Cap17Nodes
