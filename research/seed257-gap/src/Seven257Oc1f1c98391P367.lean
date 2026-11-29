import Seven257Oracle
import Seven257Oc1f1c98390
import Seven257Oc1f1c98391P365
import Seven257Oc1f1c98391P366

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s367 : S := (4194272,[3,127,191,1663,16381,149503,253951,524287,4194271],113)
theorem h367 : Closed CapacityOracle.transition s367 := by
  apply certify 21 _ [s366,s363,s361,s362,s365] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h366,h363,h361,h362,h365⟩

end CapacityFrontier
