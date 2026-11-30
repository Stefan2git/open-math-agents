import Cap17LocalOracle
import Cap17O85037e310P1K28Q1M
import Cap17O85037e310P1K28Q2M
import Cap17O85037e310P1K28Q7M

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P1K28Q11 : S := (18542,[43,73,127,223,487,12241,16381],59)
theorem hCap17O85037e310P1K28Q11 : Closed Cap17Oracle.transition sCap17O85037e310P1K28Q11 := by
  apply certify 8 _ [sCap17O85037e310P1K28Q2,sCap17O85037e310P1K28Q1,sCap17O85037e310P1K28Q7] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨hCap17O85037e310P1K28Q2,hCap17O85037e310P1K28Q1,hCap17O85037e310P1K28Q7⟩
end Cap17Nodes
