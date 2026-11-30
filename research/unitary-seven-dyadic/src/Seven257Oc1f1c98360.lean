import Seven257Oracle
import Seven257Oc1f1c98354
import Seven257Oc1f1c98359

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s240 : S := (4944,[47,61,4831,4943],32)
theorem h240 : Closed CapacityOracle.transition s240 := by
  apply certify 19 _ [s239] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h239

def s241 : S := (4832,[3,47,61,103,4831],28)
theorem h241 : Closed CapacityOracle.transition s241 := by
  apply certify 17 _ [s219,s238,s240] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h219,h238,h240⟩

def s242 : S := (2928,[3,47,61,103,151],23)
theorem h242 : Closed CapacityOracle.transition s242 := by
  apply certify 15 _ [s241] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h241

def s243 : S := (1812,[3,47,61,103,151],23)
theorem h243 : Closed CapacityOracle.transition s243 := by
  apply certify 16 _ [s242] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h242

end CapacityFrontier
