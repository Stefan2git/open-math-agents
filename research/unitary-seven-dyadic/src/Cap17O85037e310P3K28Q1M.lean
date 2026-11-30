import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P3K28Q1 : S := (536866808,[73,15583,24481,262111,1048573,22368253,116916223,536866807],149)
theorem hCap17O85037e310P3K28Q1 : Closed Cap17Oracle.transition sCap17O85037e310P3K28Q1 := by
  apply certify 6 _ [] (by decide +kernel)
  simp
end Cap17Nodes
