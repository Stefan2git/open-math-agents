import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s556 : S := (16382,[13,37,61,127,9187,16381],45)
theorem h556 : Closed CapacityOracle.transition s556 := by
  apply certify 25 _ [] (by decide +kernel)
  simp

def s557 : S := (8192,[13,37,61,127,2297,8191],42)
theorem h557 : Closed CapacityOracle.transition s557 := by
  apply certify 18 _ [s556] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h556

def s558 : S := (9398,[3,13,383,1951,9397],34)
theorem h558 : Closed CapacityOracle.transition s558 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

def s559 : S := (23088,[3,13,37,127,383,1951,16381],47)
theorem h559 : Closed CapacityOracle.transition s559 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

end CapacityFrontier
