import Seven257Oracle
import Seven257Oc1f1c98311
import Seven257Oc1f1c98312
import Seven257Oc1f1c98313

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s56 : S := (12984704,[61,1663,19423,131071,388111,524287,1048447,6152191],124)
theorem h56 : Closed CapacityOracle.transition s56 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s57 : S := (1048448,[61,751,1663,19423,131071,388111,524287,1048447],111)
theorem h57 : Closed CapacityOracle.transition s57 := by
  apply certify 16 _ [s56] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h56

def s58 : S := (499712,[751,1663,8191,19423,131071,388111,499711],98)
theorem h58 : Closed CapacityOracle.transition s58 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s59 : S := (262112,[61,127,191,751,1663,8191,19423,131071],81)
theorem h59 : Closed CapacityOracle.transition s59 := by
  apply certify 21 _ [s44,s48,s51,s52,s53,s55,s57,s58] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h44,h48,h51,h52,h53,h55,h57,h58⟩

end CapacityFrontier
