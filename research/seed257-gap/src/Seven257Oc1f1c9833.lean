import Seven257Oracle
import Seven257Oc1f1c9832

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s12 : S := (524288,[751,1663,8191,15607,24481,131071,308101,524287],112)
theorem h12 : Closed CapacityOracle.transition s12 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s13 : S := (4194272,[751,1663,8191,24481,131071,308101,499423],98)
theorem h13 : Closed CapacityOracle.transition s13 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s14 : S := (308102,[127,751,1213,1663,8191,15607,24481,131071],92)
theorem h14 : Closed CapacityOracle.transition s14 := by
  apply certify 17 _ [s11,s10,s9] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h11,h10,h9⟩

def s15 : S := (131072,[127,751,1213,1663,8191,15607,24481,131071],92)
theorem h15 : Closed CapacityOracle.transition s15 := by
  apply certify 20 _ [s14,s12,s13] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h14,h12,h13⟩

end CapacityFrontier
