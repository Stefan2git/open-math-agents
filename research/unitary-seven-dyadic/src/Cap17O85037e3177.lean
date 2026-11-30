import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s308 : S := (1685504,[11,19,127,823,7927,24481,131071,1048447],85)
theorem h308 : Closed Cap17Oracle.transition s308 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s309 : S := (131072,[11,19,127,823,7927,8191,24481,131071],78)
theorem h309 : Closed Cap17Oracle.transition s309 := by
  apply certify 18 _ [s308] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h308

def s310 : S := (7928,[11,19,127,823,6121,7927],46)
theorem h310 : Closed Cap17Oracle.transition s310 := by
  apply certify 23 _ [s309] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h309

def s311 : S := (13184,[11,103,127,1213,1531,7933,8191],60)
theorem h311 : Closed Cap17Oracle.transition s311 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end Cap17Nodes
