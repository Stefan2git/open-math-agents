import Seven257Oracle
import Seven257Oc1f1c98374

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s300 : S := (851864,[13,191,8191,18541,49141,63463,131071,524287],102)
theorem h300 : Closed CapacityOracle.transition s300 := by
  apply certify 17 _ [s298,s299] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h298,h299⟩

def s301 : S := (18542,[13,73,127,191,6143,7933,8191],59)
theorem h301 : Closed CapacityOracle.transition s301 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s302 : S := (1572512,[13,7933,16381,131071,149503,388111,524287,1572511],119)
theorem h302 : Closed CapacityOracle.transition s302 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s303 : S := (524288,[13,7933,16381,49141,131071,149503,388111,524287],114)
theorem h303 : Closed CapacityOracle.transition s303 := by
  apply certify 17 _ [s302] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h302

end CapacityFrontier
