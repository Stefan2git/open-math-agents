import Seven257Oracle
import Seven257Oc1f1c98376

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s308 : S := (9344,[13,127,191,6143,7933,8191,9343],66)
theorem h308 : Closed CapacityOracle.transition s308 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s309 : S := (7934,[13,73,127,191,6143,7933],46)
theorem h309 : Closed CapacityOracle.transition s309 := by
  apply certify 20 _ [s307,s308] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h307,h308⟩

def s310 : S := (242912,[127,191,3967,7591,16381,49141,131071],82)
theorem h310 : Closed CapacityOracle.transition s310 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s311 : S := (49142,[127,191,3967,7591,16381,24571],64)
theorem h311 : Closed CapacityOracle.transition s311 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end CapacityFrontier
