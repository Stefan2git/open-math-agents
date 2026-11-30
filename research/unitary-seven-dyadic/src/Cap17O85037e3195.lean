import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s380 : S := (2288,[3,61,151,2287],22)
theorem h380 : Closed Cap17Oracle.transition s380 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s381 : S := (251264,[11,13,151,15607,16381,49141,131071],71)
theorem h381 : Closed Cap17Oracle.transition s381 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s382 : S := (6144,[11,13,151,1951,6143],34)
theorem h382 : Closed Cap17Oracle.transition s382 := by
  apply certify 22 _ [s381] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h381

def s383 : S := (8192,[3,11,13,1951,4831,8191],41)
theorem h383 : Closed Cap17Oracle.transition s383 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end Cap17Nodes
