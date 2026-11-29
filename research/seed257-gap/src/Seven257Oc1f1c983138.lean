import Seven257Oracle
import Seven257Oc1f1c983136
import Seven257Oc1f1c983137

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s552 : S := (1524,[3,13,61,127,443],23)
theorem h552 : Closed CapacityOracle.transition s552 := by
  apply certify 23 _ [s551,s549,s550] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h551,h549,h550⟩

def s553 : S := (444,[3,3,13,37,61,127],21)
theorem h553 : Closed CapacityOracle.transition s553 := by
  apply certify 22 _ [s544] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h544

def s554 : S := (16382,[37,61,383,3301,6143,16381],54)
theorem h554 : Closed CapacityOracle.transition s554 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s555 : S := (3302,[3,37,61,383,3301],29)
theorem h555 : Closed CapacityOracle.transition s555 := by
  apply certify 22 _ [s554] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h554

end CapacityFrontier
