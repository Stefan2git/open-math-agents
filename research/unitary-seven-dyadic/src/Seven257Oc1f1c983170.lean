import Seven257Oracle
import Seven257Oc1f1c983130
import Seven257Oc1f1c983161
import Seven257Oc1f1c983162
import Seven257Oc1f1c983163
import Seven257Oc1f1c983169

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s680 : S := (131072,[3,37,61,4937,8191,131071],51)
theorem h680 : Closed CapacityOracle.transition s680 := by
  apply certify 19 _ [s679,s678] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h679,h678⟩

def s681 : S := (4938,[3,3,37,61,823],20)
theorem h681 : Closed CapacityOracle.transition s681 := by
  apply certify 17 _ [s677,s676] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h677,h676⟩

def s682 : S := (824,[3,3,37,61,103],17)
theorem h682 : Closed CapacityOracle.transition s682 := by
  apply certify 21 _ [s649,s650,s652] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h649,h650,h652⟩

def s683 : S := (104,[3,3,13,37,61],14)
theorem h683 : Closed CapacityOracle.transition s683 := by
  apply certify 25 _ [s521,s647] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h521,h647⟩

end CapacityFrontier
