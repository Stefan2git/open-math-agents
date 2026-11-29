import Seven257Oracle
import Seven257Oc1f1c9833

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s16 : S := (15608,[127,751,1213,1663,8191,12241,15607],74)
theorem h16 : Closed CapacityOracle.transition s16 := by
  apply certify 21 _ [s15] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h15

def s17 : S := (499424,[127,1213,1663,6007,12241,15607,131071],81)
theorem h17 : Closed CapacityOracle.transition s17 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s18 : S := (6008,[127,1213,1663,1951,3061,6007],59)
theorem h18 : Closed CapacityOracle.transition s18 := by
  apply certify 17 _ [s17] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h17

def s19 : S := (16382,[487,607,1531,3301,6007,8191],62)
theorem h19 : Closed CapacityOracle.transition s19 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end CapacityFrontier
