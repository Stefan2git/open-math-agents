import Cap17LocalOracle
import Cap17O85037e3132

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s132 : S := (16777184,[13,61,127,191,2503,5503,524221,4194271,16777183],109)
theorem h132 : Closed Cap17Oracle.transition s132 := by
  apply certify 17 _ [s131] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h131

def s133 : S := (4194272,[13,61,127,191,2503,5503,131071,524221,524287],99)
theorem h133 : Closed Cap17Oracle.transition s133 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s134 : S := (524222,[13,61,127,191,2503,5503,131071,524221],80)
theorem h134 : Closed Cap17Oracle.transition s134 := by
  apply certify 15 _ [s133,s130,s132] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h133,h130,h132⟩

def s135 : S := (4194272,[13,61,2503,5503,262111,776221,4194271],89)
theorem h135 : Closed Cap17Oracle.transition s135 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

end Cap17Nodes
