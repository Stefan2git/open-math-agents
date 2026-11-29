import Seven257Oracle
import Seven257Oc1f1c983100

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s404 : S := (149504,[31,103,8191,12241,49141,131071,149503],84)
theorem h404 : Closed CapacityOracle.transition s404 := by
  apply certify 22 _ [s403,s402] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h403,h402⟩

def s405 : S := (6290048,[73,103,97927,253951,524221,524287,4194271,6290047],126)
theorem h405 : Closed CapacityOracle.transition s405 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

def s406 : S := (524222,[73,103,49141,97927,131071,253951,524221],95)
theorem h406 : Closed CapacityOracle.transition s406 := by
  apply certify 15 _ [s405] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h405

def s407 : S := (507902,[73,103,49141,97927,131071,253951,262111],94)
theorem h407 : Closed CapacityOracle.transition s407 := by
  apply certify 21 _ [s406] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h406

end CapacityFrontier
