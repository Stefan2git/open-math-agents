import Seven257Oracle
import Seven257Oc1f1c98373
import Seven257Oc1f1c98374
import Seven257Oc1f1c98377

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s312 : S := (131072,[127,191,6143,7591,7933,8191],62)
theorem h312 : Closed CapacityOracle.transition s312 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

def s313 : S := (7934,[127,191,3967,6143,7591],48)
theorem h313 : Closed CapacityOracle.transition s313 := by
  apply certify 18 _ [s311,s310] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h311,h310⟩

def s314 : S := (7592,[13,73,127,191,3967,6143],45)
theorem h314 : Closed CapacityOracle.transition s314 := by
  apply certify 20 _ [s294,s293,s296,s297,s309] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h294,h293,h296,h297,h309⟩

def s315 : S := (6144,[3,13,73,127,191,3967],34)
theorem h315 : Closed CapacityOracle.transition s315 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

end CapacityFrontier
