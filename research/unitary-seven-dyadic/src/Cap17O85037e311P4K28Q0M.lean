import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e311P4K28Q0 : S := (699008,[73,223,8191,15583,24481,131071,524287,699007],107)
theorem hCap17O85037e311P4K28Q0 : Closed Cap17Oracle.transition sCap17O85037e311P4K28Q0 := by
  apply certify 8 _ [] (by decide +kernel)
  simp
end Cap17Nodes
