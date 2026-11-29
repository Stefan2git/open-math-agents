import Seven257Oracle
import Seven257Oc1f1c983140

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s564 : S := (262112,[3,13,8191,15607,75181,98047,131071],78)
theorem h564 : Closed CapacityOracle.transition s564 := by
  apply certify 19 _ [s560] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h560

def s565 : S := (499424,[13,15607,75181,98047,131071,196583],81)
theorem h565 : Closed CapacityOracle.transition s565 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s566 : S := (196584,[3,13,8191,15607,75181,98047,131071],78)
theorem h566 : Closed CapacityOracle.transition s566 := by
  apply certify 18 _ [s564,s561,s563] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h564,h561,h563⟩

def s567 : S := (36768,[3,13,37,127,383,8191,15607],49)
theorem h567 : Closed CapacityOracle.transition s567 := by
  apply certify 20 _ [s566,s565] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h566,h565⟩

end CapacityFrontier
