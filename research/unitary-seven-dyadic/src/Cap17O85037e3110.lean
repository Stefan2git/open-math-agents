import Cap17LocalOracle
import Cap17O85037e316
import Cap17O85037e317
import Cap17O85037e319

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s40 : S := (192,[3,7,43,61,73,127],25)
theorem h40 : Closed Cap17Oracle.transition s40 := by
  apply certify 20 _ [s27,s26,s29] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h27,h26,h29⟩

def s41 : S := (62,[3,7,37,43,61],17)
theorem h41 : Closed Cap17Oracle.transition s41 := by
  apply certify 23 _ [s40,s39,s38,s37] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h40,h39,h38,h37⟩

def s42 : S := (6278,[47,127,1783,3967,6277],44)
theorem h42 : Closed Cap17Oracle.transition s42 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

def s43 : S := (63464,[47,73,127,1783,5503,16381,63463],68)
theorem h43 : Closed Cap17Oracle.transition s43 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

end Cap17Nodes
