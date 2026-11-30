import Cap17LocalOracle
import Cap17O85037e3135

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s144 : S := (405782,[13,43,313,15607,131071,262111,388111],81)
theorem h144 : Closed Cap17Oracle.transition s144 := by
  apply certify 15 _ [s143] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h143

def s145 : S := (388112,[13,43,127,191,313,15607,131071,262111],77)
theorem h145 : Closed Cap17Oracle.transition s145 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s146 : S := (318008,[13,43,127,191,313,15607,131071,262111],77)
theorem h146 : Closed Cap17Oracle.transition s146 := by
  apply certify 19 _ [s145,s144] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h145,h144⟩

def s147 : S := (262112,[13,43,127,191,313,8191,15607,131071],72)
theorem h147 : Closed Cap17Oracle.transition s147 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end Cap17Nodes
