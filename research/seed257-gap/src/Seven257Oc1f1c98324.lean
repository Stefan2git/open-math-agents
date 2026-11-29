import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s96 : S := (131072,[3,151,751,1951,16381,26407,131071],71)
theorem h96 : Closed CapacityOracle.transition s96 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s97 : S := (499424,[3,151,751,26407,131071,262111,499423],83)
theorem h97 : Closed CapacityOracle.transition s97 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s98 : S := (262112,[3,151,751,8191,15607,26407,131071],73)
theorem h98 : Closed CapacityOracle.transition s98 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

def s99 : S := (226802,[3,8191,15607,26407,131071,226801],74)
theorem h99 : Closed CapacityOracle.transition s99 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

end CapacityFrontier
