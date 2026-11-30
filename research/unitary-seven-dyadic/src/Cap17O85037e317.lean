import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s28 : S := (16382,[73,127,223,257,487,8191],47)
theorem h28 : Closed Cap17Oracle.transition s28 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s29 : S := (258,[61,73,127,223,257],31)
theorem h29 : Closed Cap17Oracle.transition s29 := by
  apply certify 21 _ [s28] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h28

def s30 : S := (499424,[73,127,5503,15607,131071,170371,262111],88)
theorem h30 : Closed Cap17Oracle.transition s30 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s31 : S := (170372,[73,127,191,223,5503,8191,15607,131071],81)
theorem h31 : Closed Cap17Oracle.transition s31 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

end Cap17Nodes
