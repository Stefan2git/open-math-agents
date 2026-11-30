import Cap17LocalOracle
import Cap17O85037e3177
import Cap17O85037e3185
import Cap17O85037e3186

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s348 : S := (1214,[11,103,127,383,991,1213],42)
theorem h348 : Closed Cap17Oracle.transition s348 := by
  apply certify 20 _ [s341,s345,s344,s343,s347] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h341,h345,h344,h343,h347⟩

def s349 : S := (992,[11,31,103,127,383,607],36)
theorem h349 : Closed Cap17Oracle.transition s349 := by
  apply certify 22 _ [s311,s340] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h311,h340⟩

def s350 : S := (144848,[11,127,823,8191,19423,48991,63487,131071],92)
theorem h350 : Closed Cap17Oracle.transition s350 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s351 : S := (7874,[11,31,127,607,823,1531],41)
theorem h351 : Closed Cap17Oracle.transition s351 := by
  apply certify 22 _ [s350] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h350

end Cap17Nodes
