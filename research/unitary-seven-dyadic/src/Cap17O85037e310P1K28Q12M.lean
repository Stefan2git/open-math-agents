import Cap17LocalOracle
import Cap17O85037e310P1K28Q10M
import Cap17O85037e310P1K28Q11M

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P1K28Q12 : S := (16382,[43,73,127,223,487,12241,16381],59)
theorem hCap17O85037e310P1K28Q12 : Closed Cap17Oracle.transition sCap17O85037e310P1K28Q12 := by
  apply certify 8 _ [sCap17O85037e310P1K28Q11,sCap17O85037e310P1K28Q10] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨hCap17O85037e310P1K28Q11,hCap17O85037e310P1K28Q10⟩
end Cap17Nodes
