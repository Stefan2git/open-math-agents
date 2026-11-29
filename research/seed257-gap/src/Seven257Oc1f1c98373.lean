import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s292 : S := (786272,[3967,9931,16381,18541,24571,131071,524287],100)
theorem h292 : Closed CapacityOracle.transition s292 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s293 : S := (19862,[3967,6143,9931,16381,18541],62)
theorem h293 : Closed CapacityOracle.transition s293 := by
  apply certify 20 _ [s292] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h292

def s294 : S := (16382,[73,127,3967,6143,8191,9931],60)
theorem h294 : Closed CapacityOracle.transition s294 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s295 : S := (786272,[127,8191,9343,9931,24571,126943,131071,524287],110)
theorem h295 : Closed CapacityOracle.transition s295 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

end CapacityFrontier
