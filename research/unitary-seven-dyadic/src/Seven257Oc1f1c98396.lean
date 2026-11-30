import Seven257Oracle
import Seven257Oc1f1c98380
import Seven257Oc1f1c98382

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s384 : S := (1664,[3,13,31,73,127,191],27)
theorem h384 : Closed CapacityOracle.transition s384 := by
  apply certify 20 _ [s330,s321,s322,s329] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h330,h321,h322,h329⟩

def s385 : S := (149504,[13,31,191,1523,8191,131071,149503],70)
theorem h385 : Closed CapacityOracle.transition s385 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s386 : S := (63488,[13,73,191,1523,8191,63487],53)
theorem h386 : Closed CapacityOracle.transition s386 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s387 : S := (1524,[13,31,73,191,1523],29)
theorem h387 : Closed CapacityOracle.transition s387 := by
  apply certify 19 _ [s385,s386] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h385,h386⟩

end CapacityFrontier
