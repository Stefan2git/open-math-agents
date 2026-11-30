import Seven257Oracle
import Seven257Oc1f1c98325
import Seven257Oc1f1c98326

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s108 : S := (1812,[3,13,61,127,151,751],31)
theorem h108 : Closed CapacityOracle.transition s108 := by
  apply certify 25 _ [s105,s104,s102,s103] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h105,h104,h102,h103⟩

def s109 : S := (190754,[127,151,751,1663,16381,31231,49141,131071],92)
theorem h109 : Closed CapacityOracle.transition s109 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s110 : S := (15494,[61,127,151,751,1663,6143,8191],62)
theorem h110 : Closed CapacityOracle.transition s110 := by
  apply certify 22 _ [s109] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h109

def s111 : S := (23982272,[61,127,151,1663,6007,6143,8191,1048573],85)
theorem h111 : Closed CapacityOracle.transition s111 := by
  apply certify 12 _ [] (by decide +kernel)
  simp

end CapacityFrontier
