import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s608 : S := (15990782,[3,383,1663,37591,131071,262111,1048573,15990781],111)
theorem h608 : Closed CapacityOracle.transition s608 := by
  apply certify 12 _ [] (by decide +kernel)
  simp

def s609 : S := (6291438,[3,61,383,1663,37591,131071,262111,1048573],93)
theorem h609 : Closed CapacityOracle.transition s609 := by
  apply certify 21 _ [s608] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h608

def s610 : S := (100650624,[3,61,383,1663,262111,1048573,4811647,67108351],109)
theorem h610 : Closed CapacityOracle.transition s610 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

def s611 : S := (54493184,[3,61,383,131071,262111,1048573,4811647,54493183],115)
theorem h611 : Closed CapacityOracle.transition s611 := by
  apply certify 12 _ [] (by decide +kernel)
  simp

end CapacityFrontier
