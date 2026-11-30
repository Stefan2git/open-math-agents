import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s112 : S := (776222,[13,61,2503,5503,8191,131071,388111,524287],97)
theorem h112 : Closed Cap17Oracle.transition s112 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s113 : S := (2096894,[61,2503,131071,388111,524287,572311,2096893],108)
theorem h113 : Closed Cap17Oracle.transition s113 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s114 : S := (1048448,[61,2503,8191,131071,388111,524287,572311],100)
theorem h114 : Closed Cap17Oracle.transition s114 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s115 : S := (776222,[61,2503,8191,131071,524287,572311,776221],101)
theorem h115 : Closed Cap17Oracle.transition s115 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

end Cap17Nodes
