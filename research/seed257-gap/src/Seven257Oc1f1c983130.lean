import Seven257Oracle
import Seven257Oc1f1c983129

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s520 : S := (8192,[13,37,191,487,6121],34)
theorem h520 : Closed CapacityOracle.transition s520 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s521 : S := (6122,[13,37,191,487,6121],34)
theorem h521 : Closed CapacityOracle.transition s521 := by
  apply certify 17 _ [s520,s519] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h520,h519⟩

def s522 : S := (249728,[13,761,1951,3547,8191,131071],62)
theorem h522 : Closed CapacityOracle.transition s522 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

def s523 : S := (762,[3,3,13,37,61,127],21)
theorem h523 : Closed CapacityOracle.transition s523 := by
  apply certify 23 _ [] (by decide +kernel)
  simp

end CapacityFrontier
