import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s7 : S := (699008,[43,127,223,487,8191,9343,12241,131071,524287],101)
theorem h7 : Closed Cap17Oracle.transition s7 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end Cap17Nodes
