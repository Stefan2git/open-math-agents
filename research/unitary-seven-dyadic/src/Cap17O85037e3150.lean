import Cap17LocalOracle
import Cap17O85037e3149

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s200 : S := (524288,[127,631,5503,8191,13183,131071,195967,499423,524287],124)
theorem h200 : Closed Cap17Oracle.transition s200 := by
  apply certify 23 _ [] (by decide +kernel)
  simp

def s201 : S := (195968,[127,631,1531,5503,8191,13183,15607,131071],93)
theorem h201 : Closed Cap17Oracle.transition s201 := by
  apply certify 19 _ [s199,s198] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h199,h198⟩

def s202 : S := (15608,[127,631,1531,1951,5503,8191,13183],73)
theorem h202 : Closed Cap17Oracle.transition s202 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s203 : S := (13184,[103,127,631,1531,1951,5503,8191],66)
theorem h203 : Closed Cap17Oracle.transition s203 := by
  apply certify 23 _ [s197] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h197

end Cap17Nodes
