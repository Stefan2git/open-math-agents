import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s220 : S := (50264,[47,61,103,4831,8191,24571],54)
theorem h220 : Closed CapacityOracle.transition s220 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s221 : S := (499712,[47,61,103,49141,154591,262111],65)
theorem h221 : Closed CapacityOracle.transition s221 := by
  apply certify 12 _ [] (by decide +kernel)
  simp

def s222 : S := (262112,[47,61,103,8191,49141,154591],60)
theorem h222 : Closed CapacityOracle.transition s222 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s223 : S := (183488,[47,61,103,8191,49141,154591],60)
theorem h223 : Closed CapacityOracle.transition s223 := by
  apply certify 19 _ [s222,s221] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h222,h221⟩

end CapacityFrontier
