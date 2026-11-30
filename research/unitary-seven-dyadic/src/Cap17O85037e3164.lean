import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s256 : S := (262112,[43,47,127,1663,8191,40063,63463],69)
theorem h256 : Closed Cap17Oracle.transition s256 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s257 : S := (63464,[43,47,127,1663,7933,8191,40063],66)
theorem h257 : Closed Cap17Oracle.transition s257 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s258 : S := (3968,[31,43,47,127,313,1663],38)
theorem h258 : Closed Cap17Oracle.transition s258 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s259 : S := (312644,[43,127,2503,131071,253951,262111,312643],91)
theorem h259 : Closed Cap17Oracle.transition s259 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end Cap17Nodes
