import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P3K28Q6 : S := (67108352,[127,223,15583,262111,1048573,8421463,38273023,67108351],137)
theorem hCap17O85037e310P3K28Q6 : Closed Cap17Oracle.transition sCap17O85037e310P3K28Q6 := by
  apply certify 7 _ [] (by decide +kernel)
  simp
end Cap17Nodes
