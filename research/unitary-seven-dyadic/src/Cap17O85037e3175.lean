import Cap17LocalOracle
import Cap17O85037e3118
import Cap17O85037e3155
import Cap17O85037e3156
import Cap17O85037e3174

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s300 : S := (4988,[103,127,3967,4987],34)
theorem h300 : Closed Cap17Oracle.transition s300 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s301 : S := (30,[3,5,11,13],7)
theorem h301 : Closed Cap17Oracle.transition s301 := by
  apply certify 21 _ [s73,s222,s224,s297] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h73,h222,h224,h297⟩

def s302 : S := (608,[13,43,47,127,607],27)
theorem h302 : Closed Cap17Oracle.transition s302 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s303 : S := (104,[3,11,13,73],11)
theorem h303 : Closed Cap17Oracle.transition s303 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

end Cap17Nodes
