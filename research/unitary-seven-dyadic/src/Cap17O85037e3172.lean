import Cap17LocalOracle
import Cap17O85037e3166
import Cap17O85037e3170
import Cap17O85037e3171

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s288 : S := (80,[13,31,43,47,79],22)
theorem h288 : Closed Cap17Oracle.transition s288 := by
  apply certify 23 _ [s265,s281,s282,s287] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h265,h281,h282,h287⟩

def s289 : S := (5114,[43,103,487,751,5113],39)
theorem h289 : Closed Cap17Oracle.transition s289 := by
  apply certify 23 _ [] (by decide +kernel)
  simp

def s290 : S := (488,[5,43,47,103,487],25)
theorem h290 : Closed Cap17Oracle.transition s290 := by
  apply certify 18 _ [s289] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h289

def s291 : S := (33548288,[13,43,79,6007,16381,499423,1048573,4194271],99)
theorem h291 : Closed Cap17Oracle.transition s291 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end Cap17Nodes
