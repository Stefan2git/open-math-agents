import Cap17LocalOracle
import Cap17O85037e310P0K28Q5M
import Cap17O85037e310P0K28Q6M
import Cap17O85037e310P0K28Q7M

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P0K28Q8 : S := (100448,[43,73,127,223,487,16381,24481],60)
theorem hCap17O85037e310P0K28Q8 : Closed Cap17Oracle.transition sCap17O85037e310P0K28Q8 := by
  apply certify 8 _ [sCap17O85037e310P0K28Q7,sCap17O85037e310P0K28Q6,sCap17O85037e310P0K28Q5] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨hCap17O85037e310P0K28Q7,hCap17O85037e310P0K28Q6,hCap17O85037e310P0K28Q5⟩
end Cap17Nodes
