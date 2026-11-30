import Cap17LocalOracle
import Cap17O85037e3152

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s212 : S := (5504,[79,103,127,487,1531,5503],48)
theorem h212 : Closed Cap17Oracle.transition s212 := by
  apply certify 22 _ [s211] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h211

def s213 : S := (80264,[43,79,103,127,487,6121],43)
theorem h213 : Closed Cap17Oracle.transition s213 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s214 : S := (488,[43,79,103,127,383,487],39)
theorem h214 : Closed Cap17Oracle.transition s214 := by
  apply certify 18 _ [s212,s213] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h212,h213⟩

def s215 : S := (384,[3,43,61,79,103,127],29)
theorem h215 : Closed Cap17Oracle.transition s215 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

end Cap17Nodes
