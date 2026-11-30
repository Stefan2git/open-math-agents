import Seven257Oracle
import Seven257Oc1f1c983114
import Seven257Oc1f1c983116
import Seven257Oc1f1c983117
import Seven257Oc1f1c983118

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s476 : S := (13184,[3,73,3967,6121,8191,13183],55)
theorem h476 : Closed CapacityOracle.transition s476 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s477 : S := (8192,[3,73,103,3967,6121,8191],48)
theorem h477 : Closed CapacityOracle.transition s477 := by
  apply certify 18 _ [s474,s475,s476] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h474,h475,h476⟩

def s478 : S := (6144,[3,73,103,3967,6121],35)
theorem h478 : Closed CapacityOracle.transition s478 := by
  apply certify 21 _ [s466,s469,s477] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h466,h469,h477⟩

def s479 : S := (6122,[3,73,103,3061,3967],34)
theorem h479 : Closed CapacityOracle.transition s479 := by
  apply certify 17 _ [s457,s464,s465] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h457,h464,h465⟩

end CapacityFrontier
