import Cap17LocalOracle
import Cap17O85037e3116
import Cap17O85037e3117

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s72 : S := (15494,[11,61,103,127,157,751],36)
theorem h72 : Closed Cap17Oracle.transition s72 := by
  apply certify 18 _ [s71] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h71

def s73 : S := (104,[11,47,61,79,103],24)
theorem h73 : Closed Cap17Oracle.transition s73 := by
  apply certify 21 _ [s65,s70,s72] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h65,h70,h72⟩

def s74 : S := (20024,[127,1117,2503,12241,15607,16381],66)
theorem h74 : Closed Cap17Oracle.transition s74 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

def s75 : S := (15608,[127,1117,2503,8191,12241,15607],65)
theorem h75 : Closed Cap17Oracle.transition s75 := by
  apply certify 17 _ [s74] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h74

end Cap17Nodes
