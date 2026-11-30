import Cap17LocalOracle
import Cap17O85037e3164

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s260 : S := (770048,[43,47,127,1663,2503,8191,63487,131071],82)
theorem h260 : Closed Cap17Oracle.transition s260 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s261 : S := (131072,[43,47,127,1663,2503,8191,63487],65)
theorem h261 : Closed Cap17Oracle.transition s261 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s262 : S := (63488,[31,43,47,127,1663,2503,8191],54)
theorem h262 : Closed Cap17Oracle.transition s262 := by
  apply certify 20 _ [s259] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h259

def s263 : S := (2504,[31,43,47,127,1663,2503],41)
theorem h263 : Closed Cap17Oracle.transition s263 := by
  apply certify 17 _ [s262,s261,s260] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h262,h261,h260⟩

end Cap17Nodes
