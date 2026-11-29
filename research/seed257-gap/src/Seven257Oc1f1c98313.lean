import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s52 : S := (2096894,[61,751,1663,19423,131071,776221,2096893],94)
theorem h52 : Closed CapacityOracle.transition s52 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s53 : S := (3405824,[61,751,8191,19423,131071,524287,3104887,3405823],118)
theorem h53 : Closed CapacityOracle.transition s53 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s54 : S := (64600898,[61,751,1663,8191,19423,388111,1048573,33554167],113)
theorem h54 : Closed CapacityOracle.transition s54 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s55 : S := (1048574,[61,751,1663,8191,19423,131071,388111,1048573],105)
theorem h55 : Closed CapacityOracle.transition s55 := by
  apply certify 14 _ [s54] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h54

end CapacityFrontier
