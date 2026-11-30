import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s320 : S := (300824,[11,31,127,1213,6121,8191,210943],65)
theorem h320 : Closed Cap17Oracle.transition s320 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s321 : S := (253952,[11,31,127,1213,6121,8191,210943],65)
theorem h321 : Closed Cap17Oracle.transition s321 := by
  apply certify 16 _ [s320] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h320

def s322 : S := (32251904,[11,31,103,127,1213,783487,2096893,4194271],91)
theorem h322 : Closed Cap17Oracle.transition s322 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s323 : S := (4194272,[11,31,103,127,1213,783487,2096893,4194271],91)
theorem h323 : Closed Cap17Oracle.transition s323 := by
  apply certify 13 _ [s322] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h322

end Cap17Nodes
