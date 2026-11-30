import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s12 : S := (131072,[127,223,3061,5503,8191,9343,15583,131071],92)
theorem h12 : Closed Cap17Oracle.transition s12 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s13 : S := (524222,[73,127,5503,6121,131071,217201,262111],87)
theorem h13 : Closed Cap17Oracle.transition s13 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s14 : S := (217202,[73,127,223,487,5503,6121,8191,131071],81)
theorem h14 : Closed Cap17Oracle.transition s14 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s15 : S := (217202,[127,223,487,5503,6121,8191,131071,149503],92)
theorem h15 : Closed Cap17Oracle.transition s15 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end Cap17Nodes
