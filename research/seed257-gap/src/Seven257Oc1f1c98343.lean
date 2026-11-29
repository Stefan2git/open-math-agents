import Seven257Oracle
import Seven257Oc1f1c98316
import Seven257Oc1f1c98317
import Seven257Oc1f1c98318
import Seven257Oc1f1c98342

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s172 : S := (114,[3,13,19,47,61],17)
theorem h172 : Closed CapacityOracle.transition s172 := by
  apply certify 27 _ [s72,s71,s67,s70,s168] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h72,h71,h67,h70,h168⟩

def s173 : S := (564,[3,19,47,103,487],23)
theorem h173 : Closed CapacityOracle.transition s173 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

def s174 : S := (3995648,[19,1951,6007,6121,16381,131071,524287,1685503],107)
theorem h174 : Closed CapacityOracle.transition s174 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s175 : S := (1048574,[19,823,1951,6007,6121,16381,131071,1048573],97)
theorem h175 : Closed CapacityOracle.transition s175 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end CapacityFrontier
