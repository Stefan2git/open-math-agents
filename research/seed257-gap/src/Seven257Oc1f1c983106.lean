import Seven257Oracle
import Seven257Oc1f1c983103
import Seven257Oc1f1c983104
import Seven257Oc1f1c983105

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s424 : S := (63488,[31,73,103,8191,12241,49141],56)
theorem h424 : Closed CapacityOracle.transition s424 := by
  apply certify 16 _ [s416,s415] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h416,h415⟩

def s425 : S := (49142,[31,73,103,8191,12241,49141],56)
theorem h425 : Closed CapacityOracle.transition s425 := by
  apply certify 18 _ [s424,s422,s421,s423] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h424,h422,h421,h423⟩

def s426 : S := (253952,[73,103,8191,24481,24571,253951],69)
theorem h426 : Closed CapacityOracle.transition s426 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s427 : S := (131072,[31,73,103,8191,24481,24571],56)
theorem h427 : Closed CapacityOracle.transition s427 := by
  apply certify 17 _ [s426] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h426

end CapacityFrontier
