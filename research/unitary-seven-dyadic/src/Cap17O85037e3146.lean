import Cap17LocalOracle
import Cap17O85037e3145

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s184 : S := (15608,[127,823,1951,6121,6793,8191],62)
theorem h184 : Closed Cap17Oracle.transition s184 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s185 : S := (6794,[43,79,127,823,1951,6121],48)
theorem h185 : Closed Cap17Oracle.transition s185 := by
  apply certify 20 _ [s183] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h183

def s186 : S := (1397762,[79,823,12241,131071,499423,524287,1397761],101)
theorem h186 : Closed Cap17Oracle.transition s186 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s187 : S := (524288,[79,127,823,5503,12241,131071,499423,524287],100)
theorem h187 : Closed Cap17Oracle.transition s187 := by
  apply certify 16 _ [s186] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h186

end Cap17Nodes
