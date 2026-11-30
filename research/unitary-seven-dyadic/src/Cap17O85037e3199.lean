import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s396 : S := (262112,[11,47,1663,7933,8191,19423],56)
theorem h396 : Closed Cap17Oracle.transition s396 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s397 : S := (131072,[13,31,1033,8191,19423,131071],59)
theorem h397 : Closed Cap17Oracle.transition s397 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s398 : S := (1034,[13,31,607,1033],24)
theorem h398 : Closed Cap17Oracle.transition s398 := by
  apply certify 16 _ [s397] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h397

def s399 : S := (8192,[11,13,47,607,991,8191],41)
theorem h399 : Closed Cap17Oracle.transition s399 := by
  apply certify 23 _ [] (by decide +kernel)
  simp

end Cap17Nodes
