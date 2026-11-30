import Seven257Oracle
import Seven257Oc1f1c98362

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s252 : S := (195968,[37,127,191,823,1531,126943,131071],70)
theorem h252 : Closed CapacityOracle.transition s252 := by
  apply certify 19 _ [s251] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h251

def s253 : S := (3968,[31,37,127,191,823,1531],41)
theorem h253 : Closed CapacityOracle.transition s253 := by
  apply certify 16 _ [s250] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h250

def s254 : S := (384,[31,37,103,127,191,383],36)
theorem h254 : Closed CapacityOracle.transition s254 := by
  apply certify 23 _ [s249,s253,s252] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h249,h253,h252⟩

def s255 : S := (2013458,[73,1663,16381,24481,131071,524287,1572511,2013457],119)
theorem h255 : Closed CapacityOracle.transition s255 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end CapacityFrontier
