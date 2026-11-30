import Seven257Oracle
import Seven257Oc1f1c983104

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s420 : S := (391712,[73,103,8191,49141,63487,131071,391711],89)
theorem h420 : Closed CapacityOracle.transition s420 := by
  apply certify 18 _ [s419] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h419

def s421 : S := (240608,[73,103,8191,12241,49141,63487,131071],84)
theorem h421 : Closed CapacityOracle.transition s421 := by
  apply certify 15 _ [s420] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h420

def s422 : S := (131072,[73,103,8191,12241,49141,63487],67)
theorem h422 : Closed CapacityOracle.transition s422 := by
  apply certify 16 _ [s417] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h417

def s423 : S := (97928,[73,103,8191,49141,63487,97927],70)
theorem h423 : Closed CapacityOracle.transition s423 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

end CapacityFrontier
