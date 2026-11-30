import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s268 : S := (699008,[13,47,313,991,131071,262111,524287,699007],97)
theorem h268 : Closed Cap17Oracle.transition s268 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s269 : S := (524288,[13,43,47,127,313,991,131071,262111,524287],90)
theorem h269 : Closed Cap17Oracle.transition s269 := by
  apply certify 18 _ [s268] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h268

def s270 : S := (2029568,[13,43,47,127,313,131071,524221,1048573,2029567],103)
theorem h270 : Closed Cap17Oracle.transition s270 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s271 : S := (941504,[13,43,47,127,313,991,131071,524221,524287],91)
theorem h271 : Closed Cap17Oracle.transition s271 := by
  apply certify 11 _ [s270] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h270

end Cap17Nodes
