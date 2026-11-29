import Seven257Oracle
import Seven257Oc1f1c983117

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s472 : S := (149504,[3,73,103,6121,16381,126943,131071],71)
theorem h472 : Closed CapacityOracle.transition s472 := by
  apply certify 18 _ [s471,s470] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h471,h470⟩

def s473 : S := (126944,[3,73,103,3967,6121,16381],49)
theorem h473 : Closed CapacityOracle.transition s473 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s474 : S := (90228,[3,73,103,3967,6121,16381],49)
theorem h474 : Closed CapacityOracle.transition s474 := by
  apply certify 17 _ [s473,s472] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h473,h472⟩

def s475 : S := (131072,[73,3967,6121,16381,79103,131071],74)
theorem h475 : Closed CapacityOracle.transition s475 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end CapacityFrontier
