import Seven257Oracle
import Seven257Oc1f1c983132

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s532 : S := (1152,[3,3,13,37,127,487],24)
theorem h532 : Closed CapacityOracle.transition s532 := by
  apply certify 19 _ [s529,s528] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h529,h528⟩

def s533 : S := (33554168,[3,13,127,487,887,16381,1048573,4194271],83)
theorem h533 : Closed CapacityOracle.transition s533 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s534 : S := (4194272,[3,13,127,487,887,16381,1048573,4194271],83)
theorem h534 : Closed CapacityOracle.transition s534 := by
  apply certify 20 _ [s533] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h533

def s535 : S := (908288,[3,13,127,487,16381,131071,524287,908287],87)
theorem h535 : Closed CapacityOracle.transition s535 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end CapacityFrontier
