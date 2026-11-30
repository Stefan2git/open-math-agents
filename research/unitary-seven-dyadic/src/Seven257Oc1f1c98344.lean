import Seven257Oracle
import Seven257Oc1f1c98343

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s176 : S := (15608,[19,823,1951,6007,6121,8191],59)
theorem h176 : Closed CapacityOracle.transition s176 := by
  apply certify 18 _ [s174,s175] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h174,h175⟩

def s177 : S := (6008,[19,823,1951,3061,6007],45)
theorem h177 : Closed CapacityOracle.transition s177 := by
  apply certify 16 _ [s176] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h176

def s178 : S := (1214,[47,61,383,607,823],35)
theorem h178 : Closed CapacityOracle.transition s178 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s179 : S := (210944,[61,103,6007,8191,12241,155383],65)
theorem h179 : Closed CapacityOracle.transition s179 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

end CapacityFrontier
