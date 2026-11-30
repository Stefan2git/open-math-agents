import Seven257Oracle
import Seven257Oc1f1c98315

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s64 : S := (499712,[61,127,191,607,751,1663,16381],60)
theorem h64 : Closed CapacityOracle.transition s64 := by
  apply certify 17 _ [s63] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h63

def s65 : S := (1664,[61,127,191,607,751,1663],46)
theorem h65 : Closed CapacityOracle.transition s65 := by
  apply certify 18 _ [s61,s64] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h61,h64⟩

def s66 : S := (39728,[13,19,127,191,487,6007,16381],54)
theorem h66 : Closed CapacityOracle.transition s66 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s67 : S := (6008,[13,19,127,191,487,6007],40)
theorem h67 : Closed CapacityOracle.transition s67 := by
  apply certify 20 _ [s66] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h66

end CapacityFrontier
