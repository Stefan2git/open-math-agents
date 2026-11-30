import Seven257Oracle
import Seven257Oc1f1c98365
import Seven257Oc1f1c98366

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s268 : S := (3062,[73,991,1523,1663,3061],45)
theorem h268 : Closed CapacityOracle.transition s268 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s269 : S := (1664,[13,73,991,1523,1531],37)
theorem h269 : Closed CapacityOracle.transition s269 := by
  apply certify 25 _ [s267] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h267

def s270 : S := (1524,[3,13,73,127,383,991],33)
theorem h270 : Closed CapacityOracle.transition s270 := by
  apply certify 26 _ [s265,s263,s264] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h265,h263,h264⟩

def s271 : S := (97928,[73,761,1663,3967,97927],51)
theorem h271 : Closed CapacityOracle.transition s271 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

end CapacityFrontier
