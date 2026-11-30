import Cap17LocalOracle
import Cap17O85037e3182

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s332 : S := (16777184,[31,103,127,6121,131071,1048447,13663231,16777183],112)
theorem h332 : Closed Cap17Oracle.transition s332 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s333 : S := (18563072,[11,31,103,127,1213,131071,524287,1048447,12535807],108)
theorem h333 : Closed Cap17Oracle.transition s333 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s334 : S := (12535808,[11,31,103,127,1213,131071,524287,1048447,12535807],108)
theorem h334 : Closed Cap17Oracle.transition s334 := by
  apply certify 16 _ [s333] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h333

def s335 : S := (1048448,[11,31,103,127,1213,6121,131071,524287,1048447],97)
theorem h335 : Closed Cap17Oracle.transition s335 := by
  apply certify 17 _ [s331,s332,s334] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h331,h332,h334⟩

end Cap17Nodes
