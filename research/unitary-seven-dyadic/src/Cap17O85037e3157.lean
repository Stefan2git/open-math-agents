import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s228 : S := (1015424,[13,47,127,5503,20023,131071,262111,524287,1015423],113)
theorem h228 : Closed Cap17Oracle.transition s228 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s229 : S := (1015424,[13,127,5503,20023,131071,262111,524287,770047,1015423],127)
theorem h229 : Closed Cap17Oracle.transition s229 := by
  apply certify 12 _ [] (by decide +kernel)
  simp

def s230 : S := (770048,[13,47,127,5503,7933,20023,131071,262111,524287],106)
theorem h230 : Closed Cap17Oracle.transition s230 := by
  apply certify 16 _ [s228] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h228

def s231 : S := (572312,[47,127,7933,20023,131071,262111,524287,572311],109)
theorem h231 : Closed Cap17Oracle.transition s231 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end Cap17Nodes
