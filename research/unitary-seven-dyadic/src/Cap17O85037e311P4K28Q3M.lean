import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e311P4K28Q3 : S := (1994624,[73,127,24481,131071,306847,524287,1048447,1994623],119)
theorem hCap17O85037e311P4K28Q3 : Closed Cap17Oracle.transition sCap17O85037e311P4K28Q3 := by
  apply certify 7 _ [] (by decide +kernel)
  simp
end Cap17Nodes
