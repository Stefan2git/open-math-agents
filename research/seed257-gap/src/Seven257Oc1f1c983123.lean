import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s492 : S := (3145722,[3,73,383,3967,131071,524287,1685503,2096893],102)
theorem h492 : Closed CapacityOracle.transition s492 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s493 : S := (2684064,[3,73,383,131071,524287,1048447,1685503,2031103],110)
theorem h493 : Closed CapacityOracle.transition s493 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s494 : S := (2031104,[3,73,823,3967,131071,524287,1048447,1568767],102)
theorem h494 : Closed CapacityOracle.transition s494 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s495 : S := (1685504,[3,73,3967,131071,524287,1048447,1568767,1685503],113)
theorem h495 : Closed CapacityOracle.transition s495 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

end CapacityFrontier
