import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P1K28Q3 : S := (524288,[127,16381,24481,100447,217201,524287],85)
theorem hCap17O85037e310P1K28Q3 : Closed Cap17Oracle.transition sCap17O85037e310P1K28Q3 := by
  apply certify 8 _ [] (by decide +kernel)
  simp
end Cap17Nodes
