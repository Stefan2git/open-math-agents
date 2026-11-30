import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s76 : S := (5504,[43,313,487,1531,3301],41)
theorem h76 : Closed Cap17Oracle.transition s76 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

def s77 : S := (24482,[13,43,127,313,487,12241],43)
theorem h77 : Closed Cap17Oracle.transition s77 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s78 : S := (318008,[13,43,487,6121,8191,131071,318007],75)
theorem h78 : Closed Cap17Oracle.transition s78 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s79 : S := (783488,[13,43,127,313,487,131071,262111,524287,783487],103)
theorem h79 : Closed Cap17Oracle.transition s79 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

end Cap17Nodes
