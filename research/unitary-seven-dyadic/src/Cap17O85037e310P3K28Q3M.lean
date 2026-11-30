import Cap17LocalOracle
import Cap17O85037e310P3K28Q1M
import Cap17O85037e310P3K28Q2M

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P3K28Q3 : S := (38273024,[73,223,15583,24481,131071,262111,1048573,22368253],118)
theorem hCap17O85037e310P3K28Q3 : Closed Cap17Oracle.transition sCap17O85037e310P3K28Q3 := by
  apply certify 8 _ [sCap17O85037e310P3K28Q2,sCap17O85037e310P3K28Q1] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨hCap17O85037e310P3K28Q2,hCap17O85037e310P3K28Q1⟩
end Cap17Nodes
