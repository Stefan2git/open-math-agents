import Seven257Oracle
import Seven257Oc1f1c98380

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s324 : S := (3145722,[3,73,191,3967,16381,52813,131071,524287],89)
theorem h324 : Closed CapacityOracle.transition s324 := by
  apply certify 17 _ [s323] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h323

def s325 : S := (126944,[3,73,191,16381,52813,126943],58)
theorem h325 : Closed CapacityOracle.transition s325 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

def s326 : S := (16382,[3,73,191,3301,3967,16381],49)
theorem h326 : Closed CapacityOracle.transition s326 := by
  apply certify 18 _ [s324,s325] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h324,h325⟩

def s327 : S := (9344,[3,73,191,3301,3967,8191],48)
theorem h327 : Closed CapacityOracle.transition s327 := by
  apply certify 21 _ [s326] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h326

end CapacityFrontier
