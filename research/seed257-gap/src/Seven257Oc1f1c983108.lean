import Seven257Oracle
import Seven257Oc1f1c983107

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s432 : S := (16382,[31,73,103,6143,12241,16381],54)
theorem h432 : Closed CapacityOracle.transition s432 := by
  apply certify 18 _ [s430,s429,s431] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h430,h429,h431⟩

def s433 : S := (149504,[31,6143,8191,12241,13183,149503],71)
theorem h433 : Closed CapacityOracle.transition s433 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s434 : S := (1572608,[31,73,6143,13183,131071,524287,783421,1048447],109)
theorem h434 : Closed CapacityOracle.transition s434 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s435 : S := (783422,[31,73,6143,8191,13183,131071,524287,783421],102)
theorem h435 : Closed CapacityOracle.transition s435 := by
  apply certify 18 _ [s434] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h434

end CapacityFrontier
