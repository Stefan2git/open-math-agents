import Seven257Oracle
import Seven257Oc1f1c98336

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s148 : S := (3405824,[61,127,151,563,1663,131071,524287],72)
theorem h148 : Closed CapacityOracle.transition s148 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s149 : S := (499712,[61,127,151,563,1663,131071],53)
theorem h149 : Closed CapacityOracle.transition s149 := by
  apply certify 18 _ [s148] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h148

def s150 : S := (564,[13,61,127,151,563],29)
theorem h150 : Closed CapacityOracle.transition s150 := by
  apply certify 19 _ [s147,s149] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h147,h149⟩

def s151 : S := (524288,[13,47,127,7247,8191,15583,131071,524287],88)
theorem h151 : Closed CapacityOracle.transition s151 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

end CapacityFrontier
