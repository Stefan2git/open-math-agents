import Seven257Oracle
import Seven257Oc1f1c98375

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s304 : S := (49142,[13,73,127,191,7933,16381,49141],63)
theorem h304 : Closed CapacityOracle.transition s304 := by
  apply certify 23 _ [s303] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h303

def s305 : S := (524288,[13,191,6143,16381,18541,63463,131071,524287],100)
theorem h305 : Closed CapacityOracle.transition s305 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s306 : S := (16382,[13,73,127,191,6143,7933,16381],60)
theorem h306 : Closed CapacityOracle.transition s306 := by
  apply certify 21 _ [s304,s305] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h304,h305⟩

def s307 : S := (9932,[13,73,127,191,6143,7933,8191],59)
theorem h307 : Closed CapacityOracle.transition s307 := by
  apply certify 17 _ [s301,s300,s306] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h301,h300,h306⟩

end CapacityFrontier
