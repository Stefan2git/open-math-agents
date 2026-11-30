import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P0K28Q4 : S := (8421464,[127,223,487,16381,149503,1048573,4194271,8421463],116)
theorem hCap17O85037e310P0K28Q4 : Closed Cap17Oracle.transition sCap17O85037e310P0K28Q4 := by
  apply certify 6 _ [] (by decide +kernel)
  simp
end Cap17Nodes
