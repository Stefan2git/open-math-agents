import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s448 : S := (24482,[31,73,4943,8191,24481],47)
theorem h448 : Closed CapacityOracle.transition s448 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s449 : S := (131072,[31,6121,8191,9343,79087,131071],73)
theorem h449 : Closed CapacityOracle.transition s449 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s450 : S := (9344,[31,73,4943,6121,8191],45)
theorem h450 : Closed CapacityOracle.transition s450 := by
  apply certify 18 _ [s448] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h448

def s451 : S := (4944,[31,73,3061,4943],31)
theorem h451 : Closed CapacityOracle.transition s451 := by
  apply certify 17 _ [s450,s449] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h450,h449⟩

end CapacityFrontier
