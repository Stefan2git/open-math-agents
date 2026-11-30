import Cap17LocalOracle
import Cap17O85037e31101

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s408 : S := (262112,[13,1823,5503,8191,131071,253951],71)
theorem h408 : Closed Cap17Oracle.transition s408 := by
  apply certify 17 _ [s407] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h407

def s409 : S := (1824,[13,31,43,1823],21)
theorem h409 : Closed Cap17Oracle.transition s409 := by
  apply certify 20 _ [s406,s408] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h406,h408⟩

def s410 : S := (3968,[3,19,31,43,1663],23)
theorem h410 : Closed Cap17Oracle.transition s410 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

def s411 : S := (1664,[3,19,31,43,1663],23)
theorem h411 : Closed Cap17Oracle.transition s411 := by
  apply certify 17 _ [s410] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h410

end Cap17Nodes
