import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s324 : S := (4194272,[11,31,103,1213,8191,524287,1554733,4194271],96)
theorem h324 : Closed Cap17Oracle.transition s324 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s325 : S := (1518008,[11,31,103,127,1213,6121,8191,131071,524287],90)
theorem h325 : Closed Cap17Oracle.transition s325 := by
  apply certify 14 _ [s324] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h324

def s326 : S := (32251904,[11,31,103,127,1213,8191,131071,1048573,12535807],102)
theorem h326 : Closed Cap17Oracle.transition s326 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s327 : S := (12535808,[11,31,103,127,1213,8191,131071,1048573,12535807],102)
theorem h327 : Closed Cap17Oracle.transition s327 := by
  apply certify 14 _ [s326] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h326

end Cap17Nodes
