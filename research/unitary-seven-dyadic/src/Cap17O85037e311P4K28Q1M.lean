import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e311P4K28Q1 : S := (532610822,[73,15583,24481,306847,524287,4194271,532610821],119)
theorem hCap17O85037e311P4K28Q1 : Closed Cap17Oracle.transition sCap17O85037e311P4K28Q1 := by
  apply certify 6 _ [] (by decide +kernel)
  simp
end Cap17Nodes
