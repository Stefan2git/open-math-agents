import Seven257Oracle
import Seven257Oc1f1c983123
import Seven257Oc1f1c983124
import Seven257Oc1f1c983125

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s504 : S := (1048448,[73,383,823,3967,8191,131071,524287,786431],101)
theorem h504 : Closed CapacityOracle.transition s504 := by
  apply certify 15 _ [s503] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h503

def s505 : S := (786432,[3,73,383,823,3967,8191,131071,524287],83)
theorem h505 : Closed CapacityOracle.transition s505 := by
  apply certify 22 _ [s502,s496,s494,s495,s497,s499,s501] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h502,h496,h494,h495,h497,h499,h501⟩

def s506 : S := (524288,[3,73,383,823,3967,8191,131071,524287],83)
theorem h506 : Closed CapacityOracle.transition s506 := by
  apply certify 17 _ [s505,s504] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h505,h504⟩

def s507 : S := (1685504,[3,73,383,823,3967,131071,262111],69)
theorem h507 : Closed CapacityOracle.transition s507 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end CapacityFrontier
