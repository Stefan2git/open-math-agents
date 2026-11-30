import Seven257Oracle
import Seven257Oc1f1c98335

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s144 : S := (131072,[13,61,127,8191,9661,18013],53)
theorem h144 : Closed CapacityOracle.transition s144 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

def s145 : S := (9662,[13,61,127,8191,9007,9661],52)
theorem h145 : Closed CapacityOracle.transition s145 := by
  apply certify 23 _ [s144,s143] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h144,h143⟩

def s146 : S := (3302,[61,151,563,3301],30)
theorem h146 : Closed CapacityOracle.transition s146 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

def s147 : S := (2252,[13,61,127,151,563],29)
theorem h147 : Closed CapacityOracle.transition s147 := by
  apply certify 20 _ [s145,s146] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h145,h146⟩

end CapacityFrontier
