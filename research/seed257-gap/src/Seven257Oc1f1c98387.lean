import Seven257Oracle
import Seven257Oc1f1c98386

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s348 : S := (253952,[3,127,191,16381,131071,242797,253951],79)
theorem h348 : Closed CapacityOracle.transition s348 := by
  apply certify 16 _ [s345,s347] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h345,h347⟩

def s349 : S := (780288,[3,127,1663,16381,131071,223087,253951,524287],101)
theorem h349 : Closed CapacityOracle.transition s349 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s350 : S := (3145722,[3,127,1663,16381,131071,223087,507901,524287],102)
theorem h350 : Closed CapacityOracle.transition s350 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s351 : S := (393144,[3,127,1663,16381,131071,223087,253951],82)
theorem h351 : Closed CapacityOracle.transition s351 := by
  apply certify 18 _ [s349,s350] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h349,h350⟩

end CapacityFrontier
