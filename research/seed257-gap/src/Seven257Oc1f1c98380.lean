import Seven257Oracle
import Seven257Oc1f1c98379

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s320 : S := (49142,[31,191,8191,9343,24571,26407],64)
theorem h320 : Closed CapacityOracle.transition s320 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

def s321 : S := (16382,[31,191,3301,6143,8191,9343],59)
theorem h321 : Closed CapacityOracle.transition s321 := by
  apply certify 21 _ [s320,s319] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h320,h319⟩

def s322 : S := (4584,[31,73,3301,4583],31)
theorem h322 : Closed CapacityOracle.transition s322 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

def s323 : S := (12123152,[3,73,191,3967,16381,52813,524287,4194271],94)
theorem h323 : Closed CapacityOracle.transition s323 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

end CapacityFrontier
