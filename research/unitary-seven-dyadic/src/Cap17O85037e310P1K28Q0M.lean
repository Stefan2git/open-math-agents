import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sCap17O85037e310P1K28Q0 : S := (6950432,[127,16381,25111,524287,4194271,6267367,6950431],118)
theorem hCap17O85037e310P1K28Q0 : Closed Cap17Oracle.transition sCap17O85037e310P1K28Q0 := by
  apply certify 7 _ [] (by decide +kernel)
  simp
end Cap17Nodes
