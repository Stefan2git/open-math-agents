import Cap17LocalOracle
import Cap17O85037e3175

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s304 : S := (44,[3,11,13,37],10)
theorem h304 : Closed Cap17Oracle.transition s304 := by
  apply certify 21 _ [s303] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h303

def s305 : S := (38,[3,11,13,19],9)
theorem h305 : Closed Cap17Oracle.transition s305 := by
  apply certify 18 _ [s302] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h302

def s306 : S := (299282,[151,823,991,8191,67231,131071],69)
theorem h306 : Closed Cap17Oracle.transition s306 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s307 : S := (7928,[11,151,191,823,991],34)
theorem h307 : Closed Cap17Oracle.transition s307 := by
  apply certify 17 _ [s306] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h306

end Cap17Nodes
