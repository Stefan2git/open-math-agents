import Seven257Oracle
import Seven257Oc1f1c983154
import Seven257Oc1f1c983155
import Seven257Oc1f1c983156

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s628 : S := (8192,[3,37,61,127,383,1663,8191],48)
theorem h628 : Closed CapacityOracle.transition s628 := by
  apply certify 16 _ [s619,s617,s618,s621,s623,s627] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h619,h617,h618,h621,h623,h627⟩

def s629 : S := (7104,[3,37,61,127,383,1663],35)
theorem h629 : Closed CapacityOracle.transition s629 := by
  apply certify 19 _ [s628] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h628

def s630 : S := (1664,[3,37,61,127,383,1663],35)
theorem h630 : Closed CapacityOracle.transition s630 := by
  apply certify 14 _ [s629] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h629

def s631 : S := (15494,[3,13,37,61,127,1531],30)
theorem h631 : Closed CapacityOracle.transition s631 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end CapacityFrontier
