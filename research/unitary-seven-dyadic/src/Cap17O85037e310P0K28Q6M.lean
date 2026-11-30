import Cap17LocalOracle
import Cap17O85037e310P0K28Q2M
import Cap17O85037e310P0K28Q3M
import Cap17O85037e310P0K28Q4M

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P0K28Q6 : S := (306848,[43,127,223,487,16381,24481,131071,149503],88)
theorem hCap17O85037e310P0K28Q6 : Closed Cap17Oracle.transition sCap17O85037e310P0K28Q6 := by
  apply certify 10 _ [sCap17O85037e310P0K28Q3,sCap17O85037e310P0K28Q2,sCap17O85037e310P0K28Q4] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨hCap17O85037e310P0K28Q3,hCap17O85037e310P0K28Q2,hCap17O85037e310P0K28Q4⟩
end Cap17Nodes
