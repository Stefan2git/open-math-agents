import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s224 : S := (1048448,[103,4831,8191,49141,131071,499711,524287,770047],118)
theorem h224 : Closed CapacityOracle.transition s224 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s225 : S := (770048,[103,4831,8191,49141,131071,499711,524287,770047],118)
theorem h225 : Closed CapacityOracle.transition s225 := by
  apply certify 18 _ [s224] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h224

def s226 : S := (309824,[61,4831,8191,49141,131071,309823],78)
theorem h226 : Closed CapacityOracle.transition s226 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s227 : S := (1572512,[47,61,103,4831,131071,262111,524287,1572511],101)
theorem h227 : Closed CapacityOracle.transition s227 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end CapacityFrontier
