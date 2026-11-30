import Cap17LocalOracle
import Cap17O85037e3166
import Cap17O85037e3168

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s276 : S := (262112,[13,43,47,127,313,991,131071,262111],71)
theorem h276 : Closed Cap17Oracle.transition s276 := by
  apply certify 15 _ [s275] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h275

def s277 : S := (131072,[13,43,47,127,313,991,8191,131071],66)
theorem h277 : Closed Cap17Oracle.transition s277 := by
  apply certify 21 _ [s267,s266,s276] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h267,h266,h276⟩

def s278 : S := (107672,[13,47,127,991,8191,107671],52)
theorem h278 : Closed Cap17Oracle.transition s278 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s279 : S := (420368,[13,43,47,127,313,7927,131071],56)
theorem h279 : Closed Cap17Oracle.transition s279 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

end Cap17Nodes
