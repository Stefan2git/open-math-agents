import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s140 : S := (249728,[13,127,191,16381,107671,131071,249727],80)
theorem h140 : Closed Cap17Oracle.transition s140 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s141 : S := (73269248,[13,43,313,262111,776221,1048573,63926143,67108351],123)
theorem h141 : Closed Cap17Oracle.transition s141 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s142 : S := (776222,[13,43,313,131071,262111,499423,524287,776221],106)
theorem h142 : Closed Cap17Oracle.transition s142 := by
  apply certify 15 _ [s141] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h141

def s143 : S := (499424,[13,43,313,131071,262111,388111,499423],86)
theorem h143 : Closed Cap17Oracle.transition s143 := by
  apply certify 16 _ [s142] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h142

end Cap17Nodes
