import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s312 : S := (97928,[11,31,1213,12241,26161],43)
theorem h312 : Closed Cap17Oracle.transition s312 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s313 : S := (4194272,[11,31,103,127,1213,24481,524287,4194271],84)
theorem h313 : Closed Cap17Oracle.transition s313 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s314 : S := (131072,[11,31,103,127,1213,24481],43)
theorem h314 : Closed Cap17Oracle.transition s314 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s315 : S := (290048,[31,127,1213,6121,8191,290047],62)
theorem h315 : Closed Cap17Oracle.transition s315 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

end Cap17Nodes
