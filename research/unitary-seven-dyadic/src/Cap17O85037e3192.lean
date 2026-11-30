import Cap17LocalOracle
import Cap17O85037e3191

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s368 : S := (264,[3,11,13,19,61],15)
theorem h368 : Closed Cap17Oracle.transition s368 := by
  apply certify 24 _ [s367,s365,s366] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h367,h365,h366⟩

def s369 : S := (228,[11,13,61,227],17)
theorem h369 : Closed Cap17Oracle.transition s369 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s370 : S := (19424,[11,13,191,1951,8191,19423],49)
theorem h370 : Closed Cap17Oracle.transition s370 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s371 : S := (262112,[13,607,15607,67231,131071,262111],74)
theorem h371 : Closed Cap17Oracle.transition s371 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

end Cap17Nodes
