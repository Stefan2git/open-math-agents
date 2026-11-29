import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s356 : S := (4657344,[3,127,191,1663,16381,131071,149503,253951,524287],108)
theorem h356 : Closed CapacityOracle.transition s356 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

def s357 : S := (16777184,[3,127,191,1663,16381,149503,253951,4194271,16777183],118)
theorem h357 : Closed CapacityOracle.transition s357 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s358 : S := (81314048,[3,127,16381,149503,524287,33554167,65011447,81314047],132)
theorem h358 : Closed CapacityOracle.transition s358 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s359 : S := (65011448,[3,127,191,1663,16381,149503,524287,8126431,33554167],121)
theorem h359 : Closed CapacityOracle.transition s359 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

end CapacityFrontier
