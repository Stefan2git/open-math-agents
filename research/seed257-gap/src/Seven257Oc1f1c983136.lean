import Seven257Oracle
import Seven257Oc1f1c983130
import Seven257Oc1f1c983135

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s544 : S := (468,[3,3,13,37,61,127],21)
theorem h544 : Closed CapacityOracle.transition s544 := by
  apply certify 24 _ [s523,s522,s543] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h523,h522,h543⟩

def s545 : S := (16382,[3,443,3301,8191,15607],45)
theorem h545 : Closed CapacityOracle.transition s545 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s546 : S := (8192,[443,1951,3301,6143],40)
theorem h546 : Closed CapacityOracle.transition s546 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s547 : S := (6144,[3,443,1951,3301],29)
theorem h547 : Closed CapacityOracle.transition s547 := by
  apply certify 18 _ [s545] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h545

end CapacityFrontier
