import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e311P4K28Q10 : S := (8334848,[43,73,127,223,24481,524221,1994623,4194271],99)
theorem hCap17O85037e311P4K28Q10 : Closed Cap17Oracle.transition sCap17O85037e311P4K28Q10 := by
  apply certify 5 _ [] (by decide +kernel)
  simp
end Cap17Nodes
