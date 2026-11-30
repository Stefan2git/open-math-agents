import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s352 : S := (892352,[73,191,1663,16381,131071,195071,253951,524287],106)
theorem h352 : Closed CapacityOracle.transition s352 := by
  apply certify 24 _ [] (by decide +kernel)
  simp

def s353 : S := (195072,[31,73,191,1663,16381,131071,195071],74)
theorem h353 : Closed CapacityOracle.transition s353 := by
  apply certify 17 _ [s352] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h352

def s354 : S := (3047424,[3,31,1663,16381,131071,149503,388111,1048573],100)
theorem h354 : Closed CapacityOracle.transition s354 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s355 : S := (524288,[3,31,1663,16381,131071,149503,388111,524287],99)
theorem h355 : Closed CapacityOracle.transition s355 := by
  apply certify 16 _ [s354] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h354

end CapacityFrontier
