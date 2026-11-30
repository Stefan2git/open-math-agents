import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s204 : S := (699008,[103,631,1951,3061,8191,131071,524287,699007],103)
theorem h204 : Closed Cap17Oracle.transition s204 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

def s205 : S := (249728,[43,103,127,631,1951,3061,8191,131071],77)
theorem h205 : Closed Cap17Oracle.transition s205 := by
  apply certify 18 _ [s204] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h204

def s206 : S := (4194272,[43,127,631,1951,3061,8191,210943,4194271],93)
theorem h206 : Closed Cap17Oracle.transition s206 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s207 : S := (131072,[43,103,127,631,1951,3061,8191,131071],77)
theorem h207 : Closed Cap17Oracle.transition s207 := by
  apply certify 16 _ [s205,s206] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h205,h206⟩

end Cap17Nodes
