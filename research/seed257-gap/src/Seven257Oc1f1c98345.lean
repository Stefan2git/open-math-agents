import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s180 : S := (524222,[61,103,6007,19423,131071,391711,524221],90)
theorem h180 : Closed CapacityOracle.transition s180 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s181 : S := (262112,[61,103,6007,12241,19423,131071,262111],84)
theorem h181 : Closed CapacityOracle.transition s181 := by
  apply certify 15 _ [s180] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h180

def s182 : S := (499712,[103,6007,8191,12241,131071,155383,499711],95)
theorem h182 : Closed CapacityOracle.transition s182 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s183 : S := (524288,[61,103,6007,8191,131071,155383,391711,524287],106)
theorem h183 : Closed CapacityOracle.transition s183 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end CapacityFrontier
