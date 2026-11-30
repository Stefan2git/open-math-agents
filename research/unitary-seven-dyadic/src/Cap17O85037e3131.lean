import Cap17LocalOracle
import Cap17O85037e3130

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s124 : S := (499712,[13,2503,5503,8191,131071,388111,499711],91)
theorem h124 : Closed Cap17Oracle.transition s124 := by
  apply certify 15 _ [s123] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h123

def s125 : S := (388112,[13,61,127,191,2503,5503,8191,131071],74)
theorem h125 : Closed Cap17Oracle.transition s125 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s126 : S := (5591042,[13,61,191,2503,131071,262111,1048573,2795521],101)
theorem h126 : Closed Cap17Oracle.transition s126 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

def s127 : S := (1048574,[13,61,127,191,2503,5503,131071,262111,1048573],99)
theorem h127 : Closed Cap17Oracle.transition s127 := by
  apply certify 18 _ [s126] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h126

end Cap17Nodes
