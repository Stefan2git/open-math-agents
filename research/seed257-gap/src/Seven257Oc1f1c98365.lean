import Seven257Oracle
import Seven257Oc1f1c98364

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s260 : S := (3884768,[73,127,1663,7927,16381,24481,49141,131071,1048573],114)
theorem h260 : Closed CapacityOracle.transition s260 := by
  apply certify 14 _ [s259] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h259

def s261 : S := (131072,[73,127,1663,7927,16381,24481,49141,131071],94)
theorem h261 : Closed CapacityOracle.transition s261 := by
  apply certify 19 _ [s257,s256,s258,s260] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h257,h256,h258,h260⟩

def s262 : S := (391712,[127,1663,7927,8191,9343,49141,391711],87)
theorem h262 : Closed CapacityOracle.transition s262 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s263 : S := (49142,[127,1663,7927,8191,9343,12241,49141],82)
theorem h263 : Closed CapacityOracle.transition s263 := by
  apply certify 14 _ [s262] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h262

end CapacityFrontier
