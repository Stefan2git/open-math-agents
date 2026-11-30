import Cap17LocalOracle
import Cap17O85037e3126
import Cap17O85037e3134
import Cap17O85037e3137

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s152 : S := (192,[13,43,61,127,157,191],33)
theorem h152 : Closed Cap17Oracle.transition s152 := by
  apply certify 22 _ [s104,s138,s151] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h104,h138,h151⟩

def s153 : S := (5024,[43,487,823,3061,5023],44)
theorem h153 : Closed Cap17Oracle.transition s153 := by
  apply certify 23 _ [] (by decide +kernel)
  simp

def s154 : S := (3062,[43,157,487,823,3061],39)
theorem h154 : Closed Cap17Oracle.transition s154 := by
  apply certify 26 _ [s153] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h153

def s155 : S := (262112,[43,823,15583,20023,24571,131071,262111],89)
theorem h155 : Closed Cap17Oracle.transition s155 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

end Cap17Nodes
