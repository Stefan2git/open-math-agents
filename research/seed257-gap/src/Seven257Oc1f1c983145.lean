import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s580 : S := (249728,[3,127,383,1951,8191,123121],54)
theorem h580 : Closed CapacityOracle.transition s580 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s581 : S := (246242,[3,127,383,1951,8191,246241],55)
theorem h581 : Closed CapacityOracle.transition s581 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s582 : S := (131072,[3,127,383,1951,8191,123121],54)
theorem h582 : Closed CapacityOracle.transition s582 := by
  apply certify 20 _ [s580,s581] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h580,h581⟩

def s583 : S := (123122,[3,127,383,1951,8191,123121],54)
theorem h583 : Closed CapacityOracle.transition s583 := by
  apply certify 19 _ [s582] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h582

end CapacityFrontier
