import Cap17LocalOracle
import Cap17O85037e3118
import Cap17O85037e3124

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s100 : S := (249728,[127,1663,8191,8221,20023,249727],72)
theorem h100 : Closed Cap17Oracle.transition s100 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s101 : S := (8222,[127,1663,1951,2503,8191,8221],62)
theorem h101 : Closed Cap17Oracle.transition s101 := by
  apply certify 21 _ [s98,s99,s100] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h98,h99,h100⟩

def s102 : S := (258,[3,13,43,61,127,157],27)
theorem h102 : Closed Cap17Oracle.transition s102 := by
  apply certify 21 _ [s75,s97] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h75,h97⟩

def s103 : S := (131072,[43,127,8191,9931,20023,31231,131071],81)
theorem h103 : Closed Cap17Oracle.transition s103 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

end Cap17Nodes
