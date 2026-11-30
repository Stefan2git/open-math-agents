import Seven257Oracle
import Seven257Oc1f1c9835

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s24 : S := (810368,[13,127,487,607,751,8191,12241,524287],80)
theorem h24 : Closed CapacityOracle.transition s24 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s25 : S := (12242,[13,127,487,607,751,6121,8191],60)
theorem h25 : Closed CapacityOracle.transition s25 := by
  apply certify 15 _ [s23] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h23

def s26 : S := (8192,[13,127,487,607,751,6121],47)
theorem h26 : Closed CapacityOracle.transition s26 := by
  apply certify 22 _ [s22] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h22

def s27 : S := (6122,[13,127,487,607,3061,6007],49)
theorem h27 : Closed CapacityOracle.transition s27 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end CapacityFrontier
