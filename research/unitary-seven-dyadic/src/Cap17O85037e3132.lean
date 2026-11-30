import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s128 : S := (572312,[61,127,191,2503,131071,262111,524287,572311],101)
theorem h128 : Closed Cap17Oracle.transition s128 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s129 : S := (31981568,[13,61,127,191,2503,5503,524221,524287,4194271],104)
theorem h129 : Closed Cap17Oracle.transition s129 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s130 : S := (20181824,[13,61,127,191,2503,5503,524221,524287,4194271],104)
theorem h130 : Closed Cap17Oracle.transition s130 := by
  apply certify 18 _ [s129] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h129

def s131 : S := (82018304,[13,61,127,191,5503,524221,4194271,16777183,82018303],124)
theorem h131 : Closed Cap17Oracle.transition s131 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

end Cap17Nodes
