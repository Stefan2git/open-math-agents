import Cap17LocalOracle
import Cap17O85037e310P1K28Q8M

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P1K28Q9 : S := (524288,[43,223,487,16381,18541,391711,524287],84)
theorem hCap17O85037e310P1K28Q9 : Closed Cap17Oracle.transition sCap17O85037e310P1K28Q9 := by
  apply certify 7 _ [sCap17O85037e310P1K28Q8] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact hCap17O85037e310P1K28Q8
end Cap17Nodes
