import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s344 : S := (388112,[3,31,16381,131071,242797,388111],70)
theorem h344 : Closed CapacityOracle.transition s344 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

def s345 : S := (485594,[3,127,191,16381,131071,242797,253951],79)
theorem h345 : Closed CapacityOracle.transition s345 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s346 : S := (8126432,[3,16381,242797,388111,524287,4194271,8126431],112)
theorem h346 : Closed CapacityOracle.transition s346 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s347 : S := (2913564,[3,16381,131071,242797,253951,388111,524287],102)
theorem h347 : Closed CapacityOracle.transition s347 := by
  apply certify 19 _ [s346] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h346

end CapacityFrontier
