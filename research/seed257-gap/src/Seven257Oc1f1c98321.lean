import Seven257Oracle
import Seven257Oc1f1c98320

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s84 : S := (6152192,[13,127,1951,24571,154591,1048447,1048573,6152191],112)
theorem h84 : Closed CapacityOracle.transition s84 := by
  apply certify 15 _ [s83] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h83

def s85 : S := (1048448,[13,127,751,1951,24571,154591,524287,1048447],98)
theorem h85 : Closed CapacityOracle.transition s85 := by
  apply certify 15 _ [s84] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h84

def s86 : S := (154592,[13,127,751,1951,8191,24571,154591],72)
theorem h86 : Closed CapacityOracle.transition s86 := by
  apply certify 17 _ [s85] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h85

def s87 : S := (524288,[13,127,751,1951,4831,8191,24571,131071],84)
theorem h87 : Closed CapacityOracle.transition s87 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

end CapacityFrontier
