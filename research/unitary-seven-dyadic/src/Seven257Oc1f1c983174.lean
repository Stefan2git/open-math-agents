import Seven257Oracle
import Seven257Oc1f1c983170
import Seven257Oc1f1c983171
import Seven257Oc1f1c983173
import Seven257Oc1f1c98360
import Seven257Oc1f1c98361

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s696 : S := (38,[3,3,13,31,37],13)
theorem h696 : Closed CapacityOracle.transition s696 := by
  apply certify 27 _ [s684,s683,s682,s681,s680,s694,s695] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h684,h683,h682,h681,h680,h694,h695⟩

def s697 : S := (20,[3,3,13,19],7)
theorem h697 : Closed CapacityOracle.transition s697 := by
  apply certify 19 _ [s247,s246,s245,s244,s243,s696] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h247,h246,h245,h244,h243,h696⟩

def s698 : S := (2144,[67,103,313,991],27)
theorem h698 : Closed CapacityOracle.transition s698 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

def s699 : S := (2504,[31,67,823,2503],28)
theorem h699 : Closed CapacityOracle.transition s699 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

end CapacityFrontier
