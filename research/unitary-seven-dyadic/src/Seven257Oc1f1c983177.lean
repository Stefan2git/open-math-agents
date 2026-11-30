import Seven257Oracle
import Seven257Oc1f1c9831
import Seven257Oc1f1c983174
import Seven257Oc1f1c983175
import Seven257Oc1f1c983176

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s708 : S := (824,[17,61,79,127,823],29)
theorem h708 : Closed CapacityOracle.transition s708 := by
  apply certify 23 _ [s707] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h707

def s709 : S := (68,[5,13,17,61],12)
theorem h709 : Closed CapacityOracle.transition s709 := by
  apply certify 22 _ [s703,s706,s708] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h703,h706,h708⟩

def s710 : S := (20,[5,13,17],6)
theorem h710 : Closed CapacityOracle.transition s710 := by
  apply certify 27 _ [s701,s700,s709] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h701,h700,h709⟩

def s711 : S := (3,[3,3,3],0)
theorem h711 : Closed CapacityOracle.transition s711 := by
  apply certify 16 _ [s7,s697,s710] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h7,h697,h710⟩

end CapacityFrontier
