import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s196 : S := (16777184,[127,631,16381,48991,499423,524287,4194271,4534471],124)
theorem h196 : Closed Cap17Oracle.transition s196 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s197 : S := (16382,[103,127,631,1531,5503,15607,16381],70)
theorem h197 : Closed Cap17Oracle.transition s197 := by
  apply certify 21 _ [s196] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h196

def s198 : S := (13393928,[127,631,5503,13183,131071,499423,524221,524287,3135487],134)
theorem h198 : Closed Cap17Oracle.transition s198 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s199 : S := (524222,[127,631,1531,5503,13183,131071,262111,499423],103)
theorem h199 : Closed Cap17Oracle.transition s199 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end Cap17Nodes
