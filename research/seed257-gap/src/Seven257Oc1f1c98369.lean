import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s276 : S := (131072,[73,8191,12241,52813,95071,131071],78)
theorem h276 : Closed CapacityOracle.transition s276 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s277 : S := (95072,[73,8191,12241,52813,95071],61)
theorem h277 : Closed CapacityOracle.transition s277 := by
  apply certify 16 _ [s276] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h276

def s278 : S := (23768,[73,2971,3301,8191,12241],52)
theorem h278 : Closed CapacityOracle.transition s278 := by
  apply certify 16 _ [s277] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h277

def s279 : S := (12242,[73,2971,3301,8191,12241],52)
theorem h279 : Closed CapacityOracle.transition s279 := by
  apply certify 18 _ [s278] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h278

end CapacityFrontier
