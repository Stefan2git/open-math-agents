import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P1K28Q4 : S := (222414848,[127,223,487,16381,100447,131071,200548351],95)
theorem hCap17O85037e310P1K28Q4 : Closed Cap17Oracle.transition sCap17O85037e310P1K28Q4 := by
  apply certify 8 _ [] (by decide +kernel)
  simp
end Cap17Nodes
