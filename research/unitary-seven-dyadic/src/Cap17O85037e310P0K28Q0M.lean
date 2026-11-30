import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P0K28Q0 : S := (306848,[127,16381,24481,131071,284407,306847],85)
theorem hCap17O85037e310P0K28Q0 : Closed Cap17Oracle.transition sCap17O85037e310P0K28Q0 := by
  apply certify 8 _ [] (by decide +kernel)
  simp
end Cap17Nodes
