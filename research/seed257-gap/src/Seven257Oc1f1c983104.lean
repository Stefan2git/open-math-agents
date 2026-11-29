import Seven257Oracle
import Seven257Oc1f1c983101
import Seven257Oc1f1c98399

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s416 : S := (97928,[31,73,103,8191,12241,49141],56)
theorem h416 : Closed CapacityOracle.transition s416 := by
  apply certify 20 _ [s398,s397,s404] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h398,h397,h404⟩

def s417 : S := (149504,[73,103,8191,12241,49141,63487],67)
theorem h417 : Closed CapacityOracle.transition s417 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s418 : S := (6267368,[73,103,8191,63487,131071,524287,1572511,6267367],117)
theorem h418 : Closed CapacityOracle.transition s418 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s419 : S := (783422,[73,103,8191,49141,63487,131071,524287,783421],109)
theorem h419 : Closed CapacityOracle.transition s419 := by
  apply certify 17 _ [s418] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h418

end CapacityFrontier
