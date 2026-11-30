import Cap17LocalOracle
import Cap17O85037e3119
import Cap17O85037e3123

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s96 : S := (2504,[13,43,127,487,1531,2503],43)
theorem h96 : Closed Cap17Oracle.transition s96 := by
  apply certify 20 _ [s95] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h95

def s97 : S := (488,[13,43,127,313,383,487],38)
theorem h97 : Closed Cap17Oracle.transition s97 := by
  apply certify 20 _ [s76,s92,s96] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h76,h92,h96⟩

def s98 : S := (1048448,[127,1663,1951,20023,263071,524287,1048447],96)
theorem h98 : Closed Cap17Oracle.transition s98 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s99 : S := (262112,[127,1663,1951,8221,20023,262111],70)
theorem h99 : Closed Cap17Oracle.transition s99 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end Cap17Nodes
