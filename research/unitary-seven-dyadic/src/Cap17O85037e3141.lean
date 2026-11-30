import Cap17LocalOracle
import Cap17O85037e3140

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s164 : S := (5504,[43,61,103,313,3061],34)
theorem h164 : Closed Cap17Oracle.transition s164 := by
  apply certify 20 _ [s162] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h162

def s165 : S := (131072,[61,5503,8191,13183,20023,48991,131071],88)
theorem h165 : Closed Cap17Oracle.transition s165 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s166 : S := (13184,[61,103,1531,2503,5503,8191],56)
theorem h166 : Closed Cap17Oracle.transition s166 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s167 : S := (499712,[43,103,2503,3061,8191,131071,499711],80)
theorem h167 : Closed Cap17Oracle.transition s167 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end Cap17Nodes
