import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P1K28Q2 : S := (25112,[43,73,127,223,487,12241,16381],59)
theorem hCap17O85037e310P1K28Q2 : Closed Cap17Oracle.transition sCap17O85037e310P1K28Q2 := by
  apply certify 5 _ [] (by decide +kernel)
  simp
end Cap17Nodes
