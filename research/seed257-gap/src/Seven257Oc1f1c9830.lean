import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s0 : S := (1952,[7,73,127,541,1951],32)
theorem h0 : Closed CapacityOracle.transition s0 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s1 : S := (1022,[61,127,541,1021],28)
theorem h1 : Closed CapacityOracle.transition s1 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

def s2 : S := (9344,[127,1087,1783,1951,8191,9343],61)
theorem h2 : Closed CapacityOracle.transition s2 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s3 : S := (217202,[17,223,487,8191,18541,131071],61)
theorem h3 : Closed CapacityOracle.transition s3 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end CapacityFrontier
