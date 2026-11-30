import Seven257Oracle
import Seven257Oc1f1c98369

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s280 : S := (9344,[2971,3301,6121,8191,9343],58)
theorem h280 : Closed CapacityOracle.transition s280 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s281 : S := (6122,[73,2971,3301,6121],38)
theorem h281 : Closed CapacityOracle.transition s281 := by
  apply certify 23 _ [s279,s280] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h279,h280⟩

def s282 : S := (97928,[743,1663,12241,16381,18541],58)
theorem h282 : Closed CapacityOracle.transition s282 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s283 : S := (11888,[73,127,1663,6121,8191,11887],59)
theorem h283 : Closed CapacityOracle.transition s283 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end CapacityFrontier
