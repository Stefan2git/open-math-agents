import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s2 : S := (262112,[127,223,8191,12241,15583,25111,131071],83)
theorem h2 : Closed Cap17Oracle.transition s2 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

end Cap17Nodes
