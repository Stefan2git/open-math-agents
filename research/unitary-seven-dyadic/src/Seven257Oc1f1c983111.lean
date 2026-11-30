import Seven257Oracle
import Seven257Oc1f1c983106
import Seven257Oc1f1c983107
import Seven257Oc1f1c983108
import Seven257Oc1f1c983110

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s444 : S := (49142,[31,103,6121,8191,9343,24571],61)
theorem h444 : Closed CapacityOracle.transition s444 := by
  apply certify 15 _ [s442] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h442

def s445 : S := (9344,[31,73,103,6121,6143,8191],52)
theorem h445 : Closed CapacityOracle.transition s445 := by
  apply certify 19 _ [s425,s428,s432,s441] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h425,h428,h432,h441⟩

def s446 : S := (8192,[31,73,103,6121,6143,8191],52)
theorem h446 : Closed CapacityOracle.transition s446 := by
  apply certify 14 _ [s445,s444,s443] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h445,h444,h443⟩

def s447 : S := (6144,[31,73,103,6121,6143],39)
theorem h447 : Closed CapacityOracle.transition s447 := by
  apply certify 17 _ [s446] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h446

end CapacityFrontier
