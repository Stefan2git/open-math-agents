import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s560 : S := (405782,[3,8191,75181,98047,131071,405781],79)
theorem h560 : Closed CapacityOracle.transition s560 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s561 : S := (524222,[3,13,15607,75181,98047,131071,524221],84)
theorem h561 : Closed CapacityOracle.transition s561 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s562 : S := (4194272,[3,13,75181,98047,262111,499423,524287,4194271],112)
theorem h562 : Closed CapacityOracle.transition s562 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s563 : S := (499424,[3,13,75181,98047,131071,262111,499423],88)
theorem h563 : Closed CapacityOracle.transition s563 := by
  apply certify 18 _ [s562] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h562

end CapacityFrontier
