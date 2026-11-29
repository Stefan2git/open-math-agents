import Seven257Oracle
import Seven257Oc1f1c983171

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s688 : S := (123122,[751,991,8191,12241,61561],58)
theorem h688 : Closed CapacityOracle.transition s688 := by
  apply certify 23 _ [s687] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h687

def s689 : S := (61562,[751,991,8191,12241,61561],58)
theorem h689 : Closed CapacityOracle.transition s689 := by
  apply certify 17 _ [s688] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h688

def s690 : S := (16382,[751,991,8191,12241,15391],56)
theorem h690 : Closed CapacityOracle.transition s690 := by
  apply certify 20 _ [s689] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h689

def s691 : S := (12242,[13,37,751,6121,7927,8191],53)
theorem h691 : Closed CapacityOracle.transition s691 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

end CapacityFrontier
