import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P3K28Q0 : S := (16539464,[43,73,127,223,15583,131071,262111,1048573,12534271],115)
theorem hCap17O85037e310P3K28Q0 : Closed Cap17Oracle.transition sCap17O85037e310P3K28Q0 := by
  apply certify 7 _ [] (by decide +kernel)
  simp
end Cap17Nodes
