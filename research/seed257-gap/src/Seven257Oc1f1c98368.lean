import Seven257Oracle
import Seven257Oc1f1c98367

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s272 : S := (6122,[73,761,1663,3967,6121],47)
theorem h272 : Closed CapacityOracle.transition s272 := by
  apply certify 22 _ [s271] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h271

def s273 : S := (3968,[31,73,761,1663,3061],39)
theorem h273 : Closed CapacityOracle.transition s273 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s274 : S := (992,[13,31,73,383,761],29)
theorem h274 : Closed CapacityOracle.transition s274 := by
  apply certify 21 _ [s273,s272] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h273,h272⟩

def s275 : S := (762,[3,13,31,73,127,383],28)
theorem h275 : Closed CapacityOracle.transition s275 := by
  apply certify 24 _ [s270,s269,s268] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h270,h269,h268⟩

end CapacityFrontier
