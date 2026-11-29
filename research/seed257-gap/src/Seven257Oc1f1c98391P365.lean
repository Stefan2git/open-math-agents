import Seven257Oracle
import Seven257Oc1f1c98391P364

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s365 : S := (2147483648,[3,127,191,1663,16381,149503,4194271,8126431,16777183,2147483647],154)
theorem h365 : Closed CapacityOracle.transition s365 := by
  apply certify 20 _ [s364] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h364

end CapacityFrontier
