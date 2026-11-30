import Seven257Oracle
import Seven257Oc1f1c98324

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s100 : S := (196584,[3,151,751,8191,15607,26407,131071],73)
theorem h100 : Closed CapacityOracle.transition s100 := by
  apply certify 21 _ [s98,s97,s99] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h98,h97,h99⟩

def s101 : S := (15608,[3,151,751,3301,8191,15607],53)
theorem h101 : Closed CapacityOracle.transition s101 := by
  apply certify 20 _ [s100] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h100

def s102 : S := (6144,[3,151,751,1951,3301],37)
theorem h102 : Closed CapacityOracle.transition s102 := by
  apply certify 18 _ [s96,s101] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h96,h101⟩

def s103 : S := (6008,[3,151,1951,3301,6007],40)
theorem h103 : Closed CapacityOracle.transition s103 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

end CapacityFrontier
