import Seven257Oracle
import Seven257Oc1f1c98398

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s396 : S := (9344,[3,31,103,6121,8191,9343],48)
theorem h396 : Closed CapacityOracle.transition s396 := by
  apply certify 19 _ [s395] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h395

def s397 : S := (507902,[73,49141,131071,210943,253951,262111,391711],107)
theorem h397 : Closed CapacityOracle.transition s397 := by
  apply certify 25 _ [] (by decide +kernel)
  simp

def s398 : S := (210944,[31,73,103,8191,12241,49141,131071],73)
theorem h398 : Closed CapacityOracle.transition s398 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s399 : S := (524222,[103,49141,131071,149503,253951,391711,524221],108)
theorem h399 : Closed CapacityOracle.transition s399 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

end CapacityFrontier
