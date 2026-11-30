import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s572 : S := (131072,[3,127,1951,8191,30781,98047,131071],77)
theorem h572 : Closed CapacityOracle.transition s572 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s573 : S := (492488,[3,127,383,1951,61561,131071,262111],75)
theorem h573 : Closed CapacityOracle.transition s573 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s574 : S := (262112,[3,127,383,1951,8191,61561,131071],70)
theorem h574 : Closed CapacityOracle.transition s574 := by
  apply certify 23 _ [] (by decide +kernel)
  simp

def s575 : S := (1048574,[3,127,383,61561,131071,249727,1048447,1048573],104)
theorem h575 : Closed CapacityOracle.transition s575 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

end CapacityFrontier
