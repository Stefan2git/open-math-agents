import Seven257Oracle
import Seven257Oc1f1c983129
import Seven257Oc1f1c98363

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s684 : S := (62,[3,3,13,31,37],13)
theorem h684 : Closed CapacityOracle.transition s684 := by
  apply certify 23 _ [s254,s518] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h254,h518⟩

def s685 : S := (444518,[37,1663,6007,6121,7933,16381,131071],81)
theorem h685 : Closed CapacityOracle.transition s685 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s686 : S := (783422,[751,991,8191,61561,131071,391711,524287],99)
theorem h686 : Closed CapacityOracle.transition s686 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s687 : S := (262112,[751,991,8191,12241,61561,131071],75)
theorem h687 : Closed CapacityOracle.transition s687 := by
  apply certify 18 _ [s686] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h686

end CapacityFrontier
