import Seven257Oracle
import Seven257Oc1f1c98338
import Seven257Oc1f1c98339

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s160 : S := (6144,[13,47,127,151,487,6143],41)
theorem h160 : Closed CapacityOracle.transition s160 := by
  apply certify 17 _ [s159,s155,s157,s158] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h159,h155,h157,h158⟩

def s161 : S := (9662,[3,13,47,127,487,9661],36)
theorem h161 : Closed CapacityOracle.transition s161 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s162 : S := (770048,[3,13,47,127,487,4831,8191,524287],67)
theorem h162 : Closed CapacityOracle.transition s162 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s163 : S := (524288,[3,13,47,127,487,4831,8191,524287],67)
theorem h163 : Closed CapacityOracle.transition s163 := by
  apply certify 16 _ [s162] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h162

end CapacityFrontier
