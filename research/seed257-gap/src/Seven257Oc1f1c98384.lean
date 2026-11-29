import Seven257Oracle
import Seven257Oc1f1c98383

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s336 : S := (1048448,[3,191,1663,8191,18541,63487,131071,524287],95)
theorem h336 : Closed CapacityOracle.transition s336 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s337 : S := (131072,[3,191,1663,8191,18541,63487,131071],76)
theorem h337 : Closed CapacityOracle.transition s337 := by
  apply certify 20 _ [s336,s335,s334] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h336,h335,h334⟩

def s338 : S := (149504,[3,31,73,127,191,1663,16381],48)
theorem h338 : Closed CapacityOracle.transition s338 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s339 : S := (33548288,[3,73,1663,507901,776221,1048573,4194271,33548287],120)
theorem h339 : Closed CapacityOracle.transition s339 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

end CapacityFrontier
