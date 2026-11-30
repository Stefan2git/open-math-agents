import Cap17LocalOracle
import Cap17O85037e311P4K28Q10M

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e311P4K28Q11 : S := (1994624,[43,73,127,223,24481,131071,524221,1994623],94)
theorem hCap17O85037e311P4K28Q11 : Closed Cap17Oracle.transition sCap17O85037e311P4K28Q11 := by
  apply certify 9 _ [sCap17O85037e311P4K28Q10] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact hCap17O85037e311P4K28Q10
end Cap17Nodes
