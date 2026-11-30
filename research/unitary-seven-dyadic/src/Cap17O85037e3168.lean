import Cap17LocalOracle
import Cap17O85037e3167

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s272 : S := (2029568,[13,43,127,313,131071,524221,524287,770047,2029567],116)
theorem h272 : Closed Cap17Oracle.transition s272 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s273 : S := (764972,[13,43,47,127,313,991,131071,524221,524287],91)
theorem h273 : Closed Cap17Oracle.transition s273 := by
  apply certify 16 _ [s271,s272] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h271,h272⟩

def s274 : S := (625664,[13,43,47,127,313,991,131071,524221,524287],91)
theorem h274 : Closed Cap17Oracle.transition s274 := by
  apply certify 16 _ [s273] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h273

def s275 : S := (420368,[13,43,47,127,313,991,131071,262111],71)
theorem h275 : Closed Cap17Oracle.transition s275 := by
  apply certify 16 _ [s269,s274] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h269,h274⟩

end Cap17Nodes
