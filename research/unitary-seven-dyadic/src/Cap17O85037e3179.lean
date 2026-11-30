import Cap17LocalOracle
import Cap17O85037e3178

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s316 : S := (300824,[11,31,103,127,1213,6121,262111],59)
theorem h316 : Closed Cap17Oracle.transition s316 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s317 : S := (524288,[11,103,6121,8191,253951,308101,524287],87)
theorem h317 : Closed Cap17Oracle.transition s317 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

def s318 : S := (262112,[11,103,127,1213,6121,8191,253951],67)
theorem h318 : Closed Cap17Oracle.transition s318 := by
  apply certify 17 _ [s317] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h317

def s319 : S := (253952,[11,31,103,127,1213,6121,8191],54)
theorem h319 : Closed Cap17Oracle.transition s319 := by
  apply certify 17 _ [s315,s316] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h315,h316⟩

end Cap17Nodes
