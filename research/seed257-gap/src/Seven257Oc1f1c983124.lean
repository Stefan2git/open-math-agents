import Seven257Oracle
import Seven257Oc1f1c983123

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s496 : S := (1568768,[3,73,383,823,3967,131071,524287,1048447],90)
theorem h496 : Closed CapacityOracle.transition s496 := by
  apply certify 17 _ [s492,s493] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h492,h493⟩

def s497 : S := (2096894,[3,73,383,823,3967,131071,1048573,2096893],92)
theorem h497 : Closed CapacityOracle.transition s497 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s498 : S := (25100288,[3,73,383,823,131071,1048447,1048573,16248823],103)
theorem h498 : Closed CapacityOracle.transition s498 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s499 : S := (2031104,[3,73,383,823,131071,1048447,1048573,2031103],100)
theorem h499 : Closed CapacityOracle.transition s499 := by
  apply certify 15 _ [s498] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h498

end CapacityFrontier
