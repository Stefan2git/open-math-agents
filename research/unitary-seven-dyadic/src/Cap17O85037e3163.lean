import Cap17LocalOracle
import Cap17O85037e3156
import Cap17O85037e3161
import Cap17O85037e3162

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s252 : S := (20024,[43,47,2503,3301,7933],43)
theorem h252 : Closed Cap17Oracle.transition s252 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s253 : S := (7934,[43,47,2503,3301,3967],42)
theorem h253 : Closed Cap17Oracle.transition s253 := by
  apply certify 18 _ [s248,s250,s251] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h248,h250,h251⟩

def s254 : S := (3968,[43,47,2503,3301,3967],42)
theorem h254 : Closed Cap17Oracle.transition s254 := by
  apply certify 18 _ [s253,s252] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h253,h252⟩

def s255 : S := (3302,[13,31,43,47,127,2503],34)
theorem h255 : Closed Cap17Oracle.transition s255 := by
  apply certify 20 _ [s226,s244,s245] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h226,h244,h245⟩

end Cap17Nodes
