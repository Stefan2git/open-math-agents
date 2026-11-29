import Seven257Oracle
import Seven257Oc1f1c98321
import Seven257Oc1f1c98322

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s92 : S := (8192,[3,13,127,1951,4831,6007],44)
theorem h92 : Closed CapacityOracle.transition s92 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s93 : S := (6144,[3,13,127,1951,4831,6007],44)
theorem h93 : Closed CapacityOracle.transition s93 := by
  apply certify 18 _ [s92,s90,s91] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h92,h90,h91⟩

def s94 : S := (6008,[3,13,127,751,1951,4831],41)
theorem h94 : Closed CapacityOracle.transition s94 := by
  apply certify 20 _ [s89,s86,s88] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h89,h86,h88⟩

def s95 : S := (131072,[13,127,751,3623,15607,16381,131071],73)
theorem h95 : Closed CapacityOracle.transition s95 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

end CapacityFrontier
