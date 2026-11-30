import Seven257Oracle
import Seven257Oc1f1c98389

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s360 : S := (54493184,[3,127,191,1663,16381,149503,524287,8126431,33554167],121)
theorem h360 : Closed CapacityOracle.transition s360 := by
  apply certify 18 _ [s359,s358] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h359,h358⟩

def s361 : S := (54493184,[3,127,191,1663,149503,524287,4194271,8126431,33548287],129)
theorem h361 : Closed CapacityOracle.transition s361 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

def s362 : S := (2147483648,[3,127,191,1663,149503,524287,8126431,33548287,33554167,2147483647],163)
theorem h362 : Closed CapacityOracle.transition s362 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s363 : S := (33548288,[3,127,191,1663,16381,149503,524287,4194271,8126431],118)
theorem h363 : Closed CapacityOracle.transition s363 := by
  apply certify 20 _ [s360] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h360

end CapacityFrontier
