import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P1K28Q6 : S := (116916224,[127,487,16381,24481,100447,131071,116916223],101)
theorem hCap17O85037e310P1K28Q6 : Closed Cap17Oracle.transition sCap17O85037e310P1K28Q6 := by
  apply certify 5 _ [] (by decide +kernel)
  simp
end Cap17Nodes
