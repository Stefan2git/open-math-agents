import Cap17LocalOracle
import Cap17O85037e3161

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s248 : S := (262112,[43,47,2503,3967,52813,131071,262111],81)
theorem h248 : Closed Cap17Oracle.transition s248 := by
  apply certify 17 _ [s247] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h247

def s249 : S := (126944,[43,47,3301,3967,8191,20023],58)
theorem h249 : Closed Cap17Oracle.transition s249 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s250 : S := (20024,[43,47,3301,3967,8191,20023],58)
theorem h250 : Closed Cap17Oracle.transition s250 := by
  apply certify 18 _ [s249] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h249

def s251 : S := (16382,[43,47,2503,3301,3967,16381],56)
theorem h251 : Closed Cap17Oracle.transition s251 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

end Cap17Nodes
