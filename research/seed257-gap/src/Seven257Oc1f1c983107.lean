import Seven257Oracle
import Seven257Oc1f1c983106

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s428 : S := (24482,[31,73,103,6143,8191,24481],54)
theorem h428 : Closed CapacityOracle.transition s428 := by
  apply certify 18 _ [s427] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h427

def s429 : S := (149504,[31,73,103,6143,16381,97927,131071],74)
theorem h429 : Closed CapacityOracle.transition s429 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s430 : S := (97928,[31,73,103,6143,12241,16381],54)
theorem h430 : Closed CapacityOracle.transition s430 := by
  apply certify 23 _ [] (by decide +kernel)
  simp

def s431 : S := (240608,[73,103,6143,12241,16381,63487,131071],82)
theorem h431 : Closed CapacityOracle.transition s431 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

end CapacityFrontier
