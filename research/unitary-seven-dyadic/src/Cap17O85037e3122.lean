import Cap17LocalOracle
import Cap17O85037e3119
import Cap17O85037e3121

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s88 : S := (318008,[13,43,127,313,487,6121,131071,262111],77)
theorem h88 : Closed Cap17Oracle.transition s88 := by
  apply certify 16 _ [s87,s86] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h87,h86⟩

def s89 : S := (262112,[13,43,127,313,487,6121,131071,262111],77)
theorem h89 : Closed Cap17Oracle.transition s89 := by
  apply certify 17 _ [s88] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h88

def s90 : S := (202592,[43,127,313,6121,8191,131071,202591],77)
theorem h90 : Closed Cap17Oracle.transition s90 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s91 : S := (107672,[13,43,127,313,487,6121,8191],55)
theorem h91 : Closed Cap17Oracle.transition s91 := by
  apply certify 21 _ [s78,s89,s90] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h78,h89,h90⟩

end Cap17Nodes
