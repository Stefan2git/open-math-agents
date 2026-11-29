import Seven257Oracle
import Seven257Oc1f1c983138
import Seven257Oc1f1c983139

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s596 : S := (1952,[3,13,37,61,127,383],28)
theorem h596 : Closed CapacityOracle.transition s596 := by
  apply certify 20 _ [s555,s557] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h555,h557⟩

def s597 : S := (72224,[3,127,383,1663,8191,72223],53)
theorem h597 : Closed CapacityOracle.transition s597 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s598 : S := (72224,[37,61,383,1663,8191,48767],55)
theorem h598 : Closed CapacityOracle.transition s598 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s599 : S := (1568768,[3,383,1663,37591,131071,499711,1048447,1048573],108)
theorem h599 : Closed CapacityOracle.transition s599 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

end CapacityFrontier
