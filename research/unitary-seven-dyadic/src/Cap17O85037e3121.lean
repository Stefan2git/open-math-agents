import Cap17LocalOracle
import Cap17O85037e3119
import Cap17O85037e3120

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s84 : S := (16777184,[13,43,127,313,487,524221,783487,4194271,16777183],114)
theorem h84 : Closed Cap17Oracle.transition s84 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s85 : S := (783488,[13,43,127,313,487,6121,131071,524221,524287],97)
theorem h85 : Closed Cap17Oracle.transition s85 := by
  apply certify 18 _ [s83] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h83

def s86 : S := (524288,[13,43,127,313,487,6121,131071,524221,524287],97)
theorem h86 : Closed Cap17Oracle.transition s86 := by
  apply certify 15 _ [s85,s84] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h85,h84⟩

def s87 : S := (524222,[13,43,127,313,487,6121,131071,262111],77)
theorem h87 : Closed Cap17Oracle.transition s87 := by
  apply certify 16 _ [s79] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h79

end Cap17Nodes
