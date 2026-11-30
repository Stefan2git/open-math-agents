import Seven257Oracle
import Seven257Oc1f1c983138
import Seven257Oc1f1c983139
import Seven257Oc1f1c983142
import Seven257Oc1f1c983146
import Seven257Oc1f1c983147
import Seven257Oc1f1c983148
import Seven257Oc1f1c983149
import Seven257Oc1f1c983157
import Seven257Oc1f1c983159
import Seven257Oc1f1c983160

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s644 : S := (37592,[3,37,61,127,311,8191],37)
theorem h644 : Closed CapacityOracle.transition s644 := by
  apply certify 16 _ [s640] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h640

def s645 : S := (31232,[3,37,127,311,8191,31231],46)
theorem h645 : Closed CapacityOracle.transition s645 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s646 : S := (312,[3,3,13,37,61,127],21)
theorem h646 : Closed CapacityOracle.transition s646 := by
  apply certify 29 _ [s553,s552,s596,s558,s559,s571,s587,s591,s592,s595,s630,s638,s639] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h553,h552,h596,h558,h559,h571,h587,h591,h592,h595,h630,h638,h639⟩

def s647 : S := (128,[3,3,13,37,61,127],21)
theorem h647 : Closed CapacityOracle.transition s647 := by
  apply certify 21 _ [s646,s644,s643,s645] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h646,h644,h643,h645⟩

end CapacityFrontier
