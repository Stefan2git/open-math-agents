import Seven257Oracle
import Seven257Oc1f1c98365

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s264 : S := (16382,[127,1663,6143,7927,9343,12241,16381],80)
theorem h264 : Closed CapacityOracle.transition s264 := by
  apply certify 12 _ [] (by decide +kernel)
  simp

def s265 : S := (9344,[73,127,1663,6121,6143,7927,8191],71)
theorem h265 : Closed CapacityOracle.transition s265 := by
  apply certify 27 _ [s261] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h261

def s266 : S := (97928,[13,6091,7927,8191,9343,12241],65)
theorem h266 : Closed CapacityOracle.transition s266 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s267 : S := (7592,[13,73,991,6091,6121],41)
theorem h267 : Closed CapacityOracle.transition s267 := by
  apply certify 19 _ [s266] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h266

end CapacityFrontier
