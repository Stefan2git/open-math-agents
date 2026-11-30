import Seven257Oracle
import Seven257Oc1f1c98370

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s284 : S := (262112,[127,1663,8191,9343,12241,131071,190207],88)
theorem h284 : Closed CapacityOracle.transition s284 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s285 : S := (97928,[127,743,1663,8191,9343,12241],63)
theorem h285 : Closed CapacityOracle.transition s285 := by
  apply certify 23 _ [s284] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h284

def s286 : S := (262112,[127,1663,6121,9343,11887,131071,262111],88)
theorem h286 : Closed CapacityOracle.transition s286 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s287 : S := (8192,[73,127,743,1663,6121,8191],55)
theorem h287 : Closed CapacityOracle.transition s287 := by
  apply certify 18 _ [s282,s283,s285,s286] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h282,h283,h285,h286⟩

end CapacityFrontier
