import Cap17LocalOracle
import Cap17O85037e3129
import Cap17O85037e3131
import Cap17O85037e3132
import Cap17O85037e3133

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s136 : S := (388112,[13,61,127,191,2503,5503,131071,262111],79)
theorem h136 : Closed Cap17Oracle.transition s136 := by
  apply certify 21 _ [s127,s128,s134] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h127,h128,h134⟩

def s137 : S := (131072,[13,61,127,191,2503,5503,8191,131071],74)
theorem h137 : Closed Cap17Oracle.transition s137 := by
  apply certify 17 _ [s125,s117,s124,s136,s135] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h125,h117,h124,h136,h135⟩

def s138 : S := (5504,[13,61,127,191,2503,5503],44)
theorem h138 : Closed Cap17Oracle.transition s138 := by
  apply certify 15 _ [s137] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h137

def s139 : S := (776222,[13,1951,16381,107671,131071,524287,776221],97)
theorem h139 : Closed Cap17Oracle.transition s139 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end Cap17Nodes
