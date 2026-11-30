import Seven257Oracle
import Seven257Oc1f1c98388
import Seven257Oc1f1c98392

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s372 : S := (524288,[3,127,191,1663,16381,131071,149503,253951,524287],108)
theorem h372 : Closed CapacityOracle.transition s372 := by
  apply certify 13 _ [s371] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h371

def s373 : S := (3405824,[3,127,191,1663,16381,131071,149503,507901],90)
theorem h373 : Closed CapacityOracle.transition s373 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s374 : S := (253952,[3,127,191,1663,16381,131071,149503,253951],89)
theorem h374 : Closed CapacityOracle.transition s374 := by
  apply certify 16 _ [s372,s373] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h372,h373⟩

def s375 : S := (149504,[3,31,127,191,1663,16381,131071,149503],76)
theorem h375 : Closed CapacityOracle.transition s375 := by
  apply certify 16 _ [s355,s374] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h355,h374⟩

end CapacityFrontier
