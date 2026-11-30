import Seven257Oracle
import Seven257Oc1f1c98345

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s184 : S := (391712,[61,103,6007,8191,12241,131071,155383],82)
theorem h184 : Closed CapacityOracle.transition s184 := by
  apply certify 17 _ [s182] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h182

def s185 : S := (155384,[61,103,6007,8191,12241,19423,131071],79)
theorem h185 : Closed CapacityOracle.transition s185 := by
  apply certify 19 _ [s181] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h181

def s186 : S := (131072,[61,103,6007,8191,12241,19423,131071],79)
theorem h186 : Closed CapacityOracle.transition s186 := by
  apply certify 20 _ [s185,s184,s183] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h185,h184,h183⟩

def s187 : S := (131072,[61,103,6007,8191,19423,97927],65)
theorem h187 : Closed CapacityOracle.transition s187 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

end CapacityFrontier
