import Cap17LocalOracle
import Cap17O85037e3140
import Cap17O85037e3141

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s168 : S := (210944,[43,61,103,2503,3061,8191,131071],67)
theorem h168 : Closed Cap17Oracle.transition s168 := by
  apply certify 17 _ [s167] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h167

def s169 : S := (131072,[43,61,103,2503,3061,8191],50)
theorem h169 : Closed Cap17Oracle.transition s169 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s170 : S := (3062,[43,61,103,2503,3061],37)
theorem h170 : Closed Cap17Oracle.transition s170 := by
  apply certify 15 _ [s169,s168] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h169,h168⟩

def s171 : S := (2504,[43,61,103,313,1531],33)
theorem h171 : Closed Cap17Oracle.transition s171 := by
  apply certify 23 _ [s164,s163] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h164,h163⟩

end Cap17Nodes
