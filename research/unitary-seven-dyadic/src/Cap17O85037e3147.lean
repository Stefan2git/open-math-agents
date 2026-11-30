import Cap17LocalOracle
import Cap17O85037e3146

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s188 : S := (391712,[79,127,823,5503,15607,131071,391711],81)
theorem h188 : Closed Cap17Oracle.transition s188 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s189 : S := (5504,[79,127,823,1951,3061,5503],54)
theorem h189 : Closed Cap17Oracle.transition s189 := by
  apply certify 23 _ [s187,s188] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h187,h188⟩

def s190 : S := (16382,[61,103,127,631,5503,8191,12241],64)
theorem h190 : Closed Cap17Oracle.transition s190 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s191 : S := (391712,[61,127,631,5503,13183,131071,262111,391711],98)
theorem h191 : Closed Cap17Oracle.transition s191 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

end Cap17Nodes
