import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s6 : S := (217202,[43,127,8191,9343,12241,217201],66)
theorem h6 : Closed Cap17Oracle.transition s6 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

end Cap17Nodes
