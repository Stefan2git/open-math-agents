import Cap17LocalOracle
import Cap17O85037e3157

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s232 : S := (524288,[13,47,127,5503,7933,20023,131071,262111,524287],106)
theorem h232 : Closed Cap17Oracle.transition s232 := by
  apply certify 17 _ [s230,s229,s231] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h230,h229,h231⟩

def s233 : S := (572312,[13,47,127,5503,7933,20023,131071,524221],88)
theorem h233 : Closed Cap17Oracle.transition s233 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

def s234 : S := (1397762,[13,47,7933,20023,131071,524221,524287,1397761],108)
theorem h234 : Closed Cap17Oracle.transition s234 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s235 : S := (1015424,[13,47,127,5503,20023,131071,524221,524287,1015423],114)
theorem h235 : Closed Cap17Oracle.transition s235 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

end Cap17Nodes
