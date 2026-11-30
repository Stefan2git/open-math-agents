import Seven257Oracle
import Seven257Oc1f1c983121

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s488 : S := (16382,[31,73,383,823,6143,8191],51)
theorem h488 : Closed CapacityOracle.transition s488 := by
  apply certify 16 _ [s486,s487] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h486,h487⟩

def s489 : S := (6144,[31,73,383,823,6143],38)
theorem h489 : Closed CapacityOracle.transition s489 := by
  apply certify 17 _ [s488] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h488

def s490 : S := (149504,[3,383,823,3967,8191,149503],58)
theorem h490 : Closed CapacityOracle.transition s490 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s491 : S := (1568768,[3,73,823,3967,8191,131071,1048573,1568767],96)
theorem h491 : Closed CapacityOracle.transition s491 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

end CapacityFrontier
