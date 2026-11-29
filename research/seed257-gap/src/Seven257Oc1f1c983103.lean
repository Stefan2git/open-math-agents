import Seven257Oracle
import Seven257Oc1f1c983102

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s412 : S := (507902,[73,8191,49141,97927,131071,210943,253951],100)
theorem h412 : Closed CapacityOracle.transition s412 := by
  apply certify 19 _ [s411] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h411

def s413 : S := (210944,[31,73,103,8191,49141,97927,131071],76)
theorem h413 : Closed CapacityOracle.transition s413 := by
  apply certify 15 _ [s410,s409] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h410,h409⟩

def s414 : S := (149504,[31,103,8191,49141,97927,131071,149503],87)
theorem h414 : Closed CapacityOracle.transition s414 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s415 : S := (131072,[31,73,103,8191,49141,97927,131071],76)
theorem h415 : Closed CapacityOracle.transition s415 := by
  apply certify 21 _ [s413,s412,s414] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h413,h412,h414⟩

end CapacityFrontier
