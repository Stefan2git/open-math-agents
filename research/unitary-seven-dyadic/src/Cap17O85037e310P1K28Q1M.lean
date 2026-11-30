import Cap17LocalOracle
import Cap17O85037e310P1K28Q0M

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P1K28Q1 : S := (131072,[127,223,487,12241,16381,25111,131071],79)
theorem hCap17O85037e310P1K28Q1 : Closed Cap17Oracle.transition sCap17O85037e310P1K28Q1 := by
  apply certify 9 _ [sCap17O85037e310P1K28Q0] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact hCap17O85037e310P1K28Q0
end Cap17Nodes
