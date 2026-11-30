import Seven257Oracle
import Seven257Oc1f1c98338
import Seven257Oc1f1c98340

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s164 : S := (524222,[3,13,47,127,487,4831,262111],53)
theorem h164 : Closed CapacityOracle.transition s164 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s165 : S := (8192,[3,13,47,127,487,4831,8191],48)
theorem h165 : Closed CapacityOracle.transition s165 := by
  apply certify 20 _ [s163,s164] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h163,h164⟩

def s166 : S := (4832,[3,13,47,127,151,487],30)
theorem h166 : Closed CapacityOracle.transition s166 := by
  apply certify 17 _ [s154,s153,s152,s160] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h154,h153,h152,h160⟩

def s167 : S := (3302,[3,13,47,127,151,487],30)
theorem h167 : Closed CapacityOracle.transition s167 := by
  apply certify 22 _ [s166,s161,s165] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h166,h161,h165⟩

end CapacityFrontier
