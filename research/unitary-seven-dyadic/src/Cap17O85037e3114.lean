import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s56 : S := (854,[7,37,43,61,127,751],32)
theorem h56 : Closed Cap17Oracle.transition s56 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s57 : S := (8192,[37,47,127,1201,1951,8191],48)
theorem h57 : Closed Cap17Oracle.transition s57 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s58 : S := (524288,[61,601,751,8191,37591,131071,524287],85)
theorem h58 : Closed Cap17Oracle.transition s58 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s59 : S := (131072,[61,601,751,8191,37591,131071],66)
theorem h59 : Closed Cap17Oracle.transition s59 := by
  apply certify 20 _ [s58] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h58

end Cap17Nodes
