import Seven257Oracle
import Seven257Oc1f1c983122

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s500 : S := (612366632,[3,73,383,131071,1048447,1048573,1685503,519962623],119)
theorem h500 : Closed CapacityOracle.transition s500 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s501 : S := (1685504,[3,73,383,3967,131071,1048447,1048573,1685503],102)
theorem h501 : Closed CapacityOracle.transition s501 := by
  apply certify 21 _ [s500] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h500

def s502 : S := (1048448,[3,73,383,823,3967,8191,131071,524287],83)
theorem h502 : Closed CapacityOracle.transition s502 := by
  apply certify 19 _ [s491] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h491

def s503 : S := (1048574,[73,383,823,3967,8191,131071,524287,786431],101)
theorem h503 : Closed CapacityOracle.transition s503 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end CapacityFrontier
