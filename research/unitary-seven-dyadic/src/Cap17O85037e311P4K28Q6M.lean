import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e311P4K28Q6 : S := (11184128,[73,223,24481,262111,524287,1994623,4194271,11184127],128)
theorem hCap17O85037e311P4K28Q6 : Closed Cap17Oracle.transition sCap17O85037e311P4K28Q6 := by
  apply certify 6 _ [] (by decide +kernel)
  simp
end Cap17Nodes
