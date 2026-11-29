import Seven257Oracle
import Seven257Oc1f1c983114
import Seven257Oc1f1c983115

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s464 : S := (13184,[73,103,3061,3967,6143,8191],58)
theorem h464 : Closed CapacityOracle.transition s464 := by
  apply certify 21 _ [s458,s462,s463] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h458,h462,h463⟩

def s465 : S := (7934,[73,103,3061,6143,7933],46)
theorem h465 : Closed CapacityOracle.transition s465 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s466 : S := (9888,[3,73,103,3967,6121],35)
theorem h466 : Closed CapacityOracle.transition s466 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

def s467 : S := (146892,[3,103,3967,9343,12241,131071],60)
theorem h467 : Closed CapacityOracle.transition s467 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

end CapacityFrontier
