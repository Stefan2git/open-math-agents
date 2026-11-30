import Seven257Oracle
import Seven257Oc1f1c983132
import Seven257Oc1f1c983133
import Seven257Oc1f1c983134

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s540 : S := (15584,[3,13,127,487,887,8191],40)
theorem h540 : Closed CapacityOracle.transition s540 := by
  apply certify 16 _ [s536] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h536

def s541 : S := (6144,[3,13,127,487,887],27)
theorem h541 : Closed CapacityOracle.transition s541 := by
  apply certify 24 _ [s540,s538,s537,s539] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h540,h538,h537,h539⟩

def s542 : S := (888,[3,3,13,37,127,487],24)
theorem h542 : Closed CapacityOracle.transition s542 := by
  apply certify 20 _ [s532,s531] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h532,h531⟩

def s543 : S := (488,[3,3,13,37,127,487],24)
theorem h543 : Closed CapacityOracle.transition s543 := by
  apply certify 18 _ [s542,s541] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h542,h541⟩

end CapacityFrontier
