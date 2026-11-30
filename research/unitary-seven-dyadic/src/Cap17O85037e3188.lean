import Cap17LocalOracle
import Cap17O85037e3177
import Cap17O85037e3187

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s352 : S := (824,[11,31,103,127,383,607],36)
theorem h352 : Closed Cap17Oracle.transition s352 := by
  apply certify 22 _ [s349,s348] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h349,h348⟩

def s353 : S := (384,[11,19,31,103,127,383],31)
theorem h353 : Closed Cap17Oracle.transition s353 := by
  apply certify 25 _ [s310,s352,s351] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h310,h352,h351⟩

def s354 : S := (126944,[19,127,823,1051,8191,126943],57)
theorem h354 : Closed Cap17Oracle.transition s354 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s355 : S := (608,[19,31,103,127,263],27)
theorem h355 : Closed Cap17Oracle.transition s355 := by
  apply certify 21 _ [s354] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h354

end Cap17Nodes
