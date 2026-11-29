import Seven257Oracle
import Seven257Oc1f1c98389

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s366 : S := (8126432,[3,127,191,1663,16381,149503,253951,524287,4194271],113)
theorem h366 : Closed CapacityOracle.transition s366 := by
  apply certify 12 _ [s357] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h357

end CapacityFrontier
