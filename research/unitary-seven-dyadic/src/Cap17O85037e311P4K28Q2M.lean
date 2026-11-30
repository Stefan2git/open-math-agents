import Cap17LocalOracle
import Cap17O85037e311P4K28Q1M

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e311P4K28Q2 : S := (4194272,[73,127,15583,24481,306847,524287,2096893,4194271],118)
theorem hCap17O85037e311P4K28Q2 : Closed Cap17Oracle.transition sCap17O85037e311P4K28Q2 := by
  apply certify 7 _ [sCap17O85037e311P4K28Q1] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact hCap17O85037e311P4K28Q1
end Cap17Nodes
