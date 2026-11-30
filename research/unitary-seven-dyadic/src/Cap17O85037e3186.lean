import Cap17LocalOracle
import Cap17O85037e3185

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s344 : S := (262112,[11,127,383,1213,7927,8191,131071,210943],86)
theorem h344 : Closed Cap17Oracle.transition s344 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s345 : S := (210944,[11,103,127,383,1213,7927,8191,131071],75)
theorem h345 : Closed Cap17Oracle.transition s345 := by
  apply certify 15 _ [s342] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h342

def s346 : S := (131072,[11,103,127,1213,7927,8191,98047,131071],83)
theorem h346 : Closed Cap17Oracle.transition s346 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s347 : S := (98048,[11,103,127,1213,7927,8191,98047],66)
theorem h347 : Closed Cap17Oracle.transition s347 := by
  apply certify 18 _ [s346] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h346

end Cap17Nodes
