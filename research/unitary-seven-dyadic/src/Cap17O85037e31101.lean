import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s404 : S := (131072,[13,19,2063,3967,8191,131071],57)
theorem h404 : Closed Cap17Oracle.transition s404 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s405 : S := (2064,[13,19,31,2063],20)
theorem h405 : Closed Cap17Oracle.transition s405 := by
  apply certify 18 _ [s404] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h404

def s406 : S := (262112,[13,31,1823,5503,131071,262111],63)
theorem h406 : Closed Cap17Oracle.transition s406 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s407 : S := (1048574,[13,1823,5503,131071,253951,1048447,1048573],98)
theorem h407 : Closed Cap17Oracle.transition s407 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

end Cap17Nodes
