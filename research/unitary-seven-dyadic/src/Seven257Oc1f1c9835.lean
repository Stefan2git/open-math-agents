import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s20 : S := (1566848,[13,127,751,15583,19423,131071,524287,1566847],101)
theorem h20 : Closed CapacityOracle.transition s20 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s21 : S := (391712,[13,127,751,12241,15583,19423,131071],75)
theorem h21 : Closed CapacityOracle.transition s21 := by
  apply certify 22 _ [s20] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h20

def s22 : S := (131072,[13,127,751,12241,15583,19423,131071],75)
theorem h22 : Closed CapacityOracle.transition s22 := by
  apply certify 17 _ [s21] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h21

def s23 : S := (16382,[13,127,487,607,751,6121,8191],60)
theorem h23 : Closed CapacityOracle.transition s23 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

end CapacityFrontier
