import Seven257Oracle
import Seven257Oc1f1c98320
import Seven257Oc1f1c98323

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s104 : S := (3302,[3,13,127,151,751,1951],36)
theorem h104 : Closed CapacityOracle.transition s104 := by
  apply certify 16 _ [s94,s93,s95] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h94,h93,h95⟩

def s105 : S := (1952,[3,13,61,127,151,751],31)
theorem h105 : Closed CapacityOracle.transition s105 := by
  apply certify 21 _ [s80] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h80

def s106 : S := (8192,[13,61,127,6007,7243,8191],51)
theorem h106 : Closed CapacityOracle.transition s106 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s107 : S := (31232,[61,751,1811,8191,26407],50)
theorem h107 : Closed CapacityOracle.transition s107 := by
  apply certify 23 _ [] (by decide +kernel)
  simp

end CapacityFrontier
