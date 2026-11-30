import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s248 : S := (7928,[127,191,1531,7621,7927],47)
theorem h248 : Closed CapacityOracle.transition s248 := by
  apply certify 25 _ [] (by decide +kernel)
  simp

def s249 : S := (992,[37,103,127,191,383,991],41)
theorem h249 : Closed CapacityOracle.transition s249 := by
  apply certify 17 _ [s248] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h248

def s250 : S := (48992,[37,191,823,1531,7873,8191],55)
theorem h250 : Closed CapacityOracle.transition s250 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s251 : S := (776222,[37,823,1531,126943,131071,388111,524287],93)
theorem h251 : Closed CapacityOracle.transition s251 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

end CapacityFrontier
