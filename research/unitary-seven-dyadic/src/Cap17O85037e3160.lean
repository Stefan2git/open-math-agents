import Cap17LocalOracle
import Cap17O85037e3159

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s240 : S := (1015424,[13,47,127,5503,8191,131071,160183,1015423],92)
theorem h240 : Closed Cap17Oracle.transition s240 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s241 : S := (33292034,[13,47,127,5503,7933,8191,131071,524287,1281463],107)
theorem h241 : Closed Cap17Oracle.transition s241 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s242 : S := (524288,[13,47,127,5503,7933,8191,131071,160183],85)
theorem h242 : Closed Cap17Oracle.transition s242 := by
  apply certify 17 _ [s239,s240] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h239,h240⟩

def s243 : S := (160184,[13,47,127,5503,7933,8191,131071,160183],85)
theorem h243 : Closed Cap17Oracle.transition s243 := by
  apply certify 16 _ [s242,s241] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h242,h241⟩

end Cap17Nodes
