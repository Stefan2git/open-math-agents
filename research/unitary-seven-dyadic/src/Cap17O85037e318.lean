import Cap17LocalOracle
import Cap17O85037e317

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s32 : S := (388112,[223,5503,8191,15607,131071,149503,388111],96)
theorem h32 : Closed Cap17Oracle.transition s32 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s33 : S := (262112,[127,191,223,5503,15607,131071,149503,262111],97)
theorem h33 : Closed Cap17Oracle.transition s33 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

def s34 : S := (149504,[127,191,223,5503,8191,15607,131071,149503],92)
theorem h34 : Closed Cap17Oracle.transition s34 := by
  apply certify 19 _ [s32,s33] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h32,h33⟩

def s35 : S := (74168,[73,127,191,223,5503,8191,15607],64)
theorem h35 : Closed Cap17Oracle.transition s35 := by
  apply certify 21 _ [s31,s30,s34] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h31,h30,h34⟩

end Cap17Nodes
