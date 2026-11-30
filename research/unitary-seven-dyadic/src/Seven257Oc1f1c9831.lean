import Seven257Oracle
import Seven257Oc1f1c9830

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s4 : S := (16382,[17,73,127,223,487,8191],43)
theorem h4 : Closed CapacityOracle.transition s4 := by
  apply certify 17 _ [s3] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h3

def s5 : S := (488,[17,73,127,223,487],30)
theorem h5 : Closed CapacityOracle.transition s5 := by
  apply certify 19 _ [s4] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h4

def s6 : S := (128,[7,17,61,73,127],22)
theorem h6 : Closed CapacityOracle.transition s6 := by
  apply certify 21 _ [s0,s1,s2,s5] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h0,h1,h2,h5⟩

def s7 : S := (18,[5,7,17],5)
theorem h7 : Closed CapacityOracle.transition s7 := by
  apply certify 22 _ [s6] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h6

end CapacityFrontier
