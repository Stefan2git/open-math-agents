import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P0K28Q1 : S := (33548288,[223,487,16381,24481,149503,1048573,4194271,22368253],125)
theorem hCap17O85037e310P0K28Q1 : Closed Cap17Oracle.transition sCap17O85037e310P0K28Q1 := by
  apply certify 7 _ [] (by decide +kernel)
  simp
end Cap17Nodes
