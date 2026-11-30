import Seven257Oracle
import Seven257Oc1f1c98356

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s228 : S := (1048574,[47,61,103,4831,49141,131071,262111,1048573],97)
theorem h228 : Closed CapacityOracle.transition s228 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

def s229 : S := (262112,[47,61,103,4831,8191,49141,131071],72)
theorem h229 : Closed CapacityOracle.transition s229 := by
  apply certify 21 _ [s225,s226] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h225,h226⟩

def s230 : S := (524288,[47,61,4831,8191,49141,131071,210943],83)
theorem h230 : Closed CapacityOracle.transition s230 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

def s231 : S := (183488,[47,61,103,4831,8191,49141,131071],72)
theorem h231 : Closed CapacityOracle.transition s231 := by
  apply certify 16 _ [s229,s227,s228,s230] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h229,h227,h228,h230⟩

end CapacityFrontier
