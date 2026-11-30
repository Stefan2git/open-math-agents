import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P3K28Q2 : S := (116916224,[73,223,15583,24481,262111,1048573,22368253,67108351],127)
theorem hCap17O85037e310P3K28Q2 : Closed Cap17Oracle.transition sCap17O85037e310P3K28Q2 := by
  apply certify 5 _ [] (by decide +kernel)
  simp
end Cap17Nodes
