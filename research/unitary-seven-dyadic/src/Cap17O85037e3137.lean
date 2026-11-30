import Cap17LocalOracle
import Cap17O85037e3134
import Cap17O85037e3135
import Cap17O85037e3136

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s148 : S := (131072,[13,127,191,8191,15607,107671,131071],75)
theorem h148 : Closed Cap17Oracle.transition s148 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s149 : S := (107672,[13,127,191,8191,15607,107671],58)
theorem h149 : Closed Cap17Oracle.transition s149 := by
  apply certify 14 _ [s148] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h148

def s150 : S := (15608,[13,43,127,191,313,8191,15607],55)
theorem h150 : Closed Cap17Oracle.transition s150 := by
  apply certify 18 _ [s147,s146,s149] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h147,h146,h149⟩

def s151 : S := (1952,[13,43,127,191,313,1951],39)
theorem h151 : Closed Cap17Oracle.transition s151 := by
  apply certify 24 _ [s139,s140,s150] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h139,h140,h150⟩

end Cap17Nodes
