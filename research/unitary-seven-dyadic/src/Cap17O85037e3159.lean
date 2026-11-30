import Cap17LocalOracle
import Cap17O85037e3158

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s236 : S := (770048,[13,127,5503,7933,20023,131071,524221,524287,770047],121)
theorem h236 : Closed Cap17Oracle.transition s236 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

def s237 : S := (524288,[13,47,127,5503,7933,20023,131071,524221,524287],107)
theorem h237 : Closed Cap17Oracle.transition s237 := by
  apply certify 17 _ [s234,s235,s236] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h234,h235,h236⟩

def s238 : S := (262112,[13,47,127,5503,7933,20023,131071,262111],87)
theorem h238 : Closed Cap17Oracle.transition s238 := by
  apply certify 15 _ [s232,s233,s237] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h232,h233,h237⟩

def s239 : S := (1048448,[13,47,127,5503,7933,131071,160183,1048447],92)
theorem h239 : Closed Cap17Oracle.transition s239 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

end Cap17Nodes
