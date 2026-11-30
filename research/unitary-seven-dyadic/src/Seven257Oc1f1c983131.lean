import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s524 : S := (16382,[1663,5843,6143,8191,9397],58)
theorem h524 : Closed CapacityOracle.transition s524 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s525 : S := (194912,[8191,15583,49141,123127,131071,194911],90)
theorem h525 : Closed CapacityOracle.transition s525 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s526 : S := (30782,[6091,8191,15583,24571,30781],65)
theorem h526 : Closed CapacityOracle.transition s526 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s527 : S := (15584,[6091,6143,8191,15391,15583],62)
theorem h527 : Closed CapacityOracle.transition s527 := by
  apply certify 21 _ [s525,s526] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h525,h526⟩

end CapacityFrontier
