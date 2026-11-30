import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s632 : S := (31232,[3,127,1531,15391,31231],44)
theorem h632 : Closed CapacityOracle.transition s632 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s633 : S := (3135488,[3,61,127,1531,131071,246247,524287],75)
theorem h633 : Closed CapacityOracle.transition s633 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s634 : S := (499712,[3,61,127,1531,131071,246247],56)
theorem h634 : Closed CapacityOracle.transition s634 := by
  apply certify 20 _ [s633] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h633

def s635 : S := (131072,[3,61,127,1531,30781,131071],53)
theorem h635 : Closed CapacityOracle.transition s635 := by
  apply certify 18 _ [s634] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h634

end CapacityFrontier
