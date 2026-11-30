import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P1K28Q8 : S := (303775742,[43,487,391711,524287,33548287,116916223,303775741],128)
theorem hCap17O85037e310P1K28Q8 : Closed Cap17Oracle.transition sCap17O85037e310P1K28Q8 := by
  apply certify 6 _ [] (by decide +kernel)
  simp
end Cap17Nodes
