import Cap17LocalOracle
import Cap17O85037e3179
import Cap17O85037e3180
import Cap17O85037e3184

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s340 : S := (3968,[11,31,103,127,1213,3061],40)
theorem h340 : Closed Cap17Oracle.transition s340 := by
  apply certify 19 _ [s339,s319,s318,s321,s338] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h339,h319,h318,h321,h338⟩

def s341 : S := (13184,[11,127,383,991,1213,8191,13183],62)
theorem h341 : Closed Cap17Oracle.transition s341 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s342 : S := (524222,[11,103,383,7927,131071,308101,524221],82)
theorem h342 : Closed Cap17Oracle.transition s342 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s343 : S := (524222,[11,127,383,1213,7927,131071,210943,262111],91)
theorem h343 : Closed Cap17Oracle.transition s343 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end Cap17Nodes
