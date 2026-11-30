import Seven257Oracle
import Seven257Oc1f1c983128
import Seven257Oc1f1c98395
import Seven257Oc1f1c98396
import Seven257Oc1f1c98397
import Seven257Oc1f1c98398

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s516 : S := (744,[73,103,383,743],27)
theorem h516 : Closed CapacityOracle.transition s516 := by
  apply certify 17 _ [s515] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h515

def s517 : S := (104,[3,3,31,73,103],17)
theorem h517 : Closed CapacityOracle.transition s517 := by
  apply certify 19 _ [s514,s513,s512,s516] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h514,h513,h512,h516⟩

def s518 : S := (74,[3,3,13,31,73],14)
theorem h518 : Closed CapacityOracle.transition s518 := by
  apply certify 22 _ [s392,s384,s383,s387,s391,s517] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h392,h384,h383,h387,h391,h517⟩

def s519 : S := (15584,[13,37,191,6121,8191,15583],52)
theorem h519 : Closed CapacityOracle.transition s519 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

end CapacityFrontier
