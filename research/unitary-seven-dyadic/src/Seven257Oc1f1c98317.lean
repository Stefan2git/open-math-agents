import Seven257Oracle
import Seven257Oc1f1c98316
import Seven257Oc1f1c9839

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s68 : S := (155384,[13,47,127,191,487,19423,131071],60)
theorem h68 : Closed CapacityOracle.transition s68 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s69 : S := (15584,[13,47,127,191,607,15583],43)
theorem h69 : Closed CapacityOracle.transition s69 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s70 : S := (608,[13,47,127,191,487,607],38)
theorem h70 : Closed CapacityOracle.transition s70 := by
  apply certify 15 _ [s68,s69] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h68,h69⟩

def s71 : S := (488,[13,19,47,61,127,191],30)
theorem h71 : Closed CapacityOracle.transition s71 := by
  apply certify 20 _ [s38,s65] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h38,h65⟩

end CapacityFrontier
