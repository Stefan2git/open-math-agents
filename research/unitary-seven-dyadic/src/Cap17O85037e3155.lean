import Cap17LocalOracle
import Cap17O85037e3125
import Cap17O85037e3138
import Cap17O85037e3144
import Cap17O85037e3146
import Cap17O85037e3147
import Cap17O85037e3152
import Cap17O85037e3153
import Cap17O85037e3154

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s220 : S := (192,[3,43,61,79,103,127],29)
theorem h220 : Closed Cap17Oracle.transition s220 := by
  apply certify 24 _ [s215,s185,s184,s189,s210,s214,s217] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h215,h185,h184,h189,h210,h214,h217⟩

def s221 : S := (128,[3,43,61,79,103],22)
theorem h221 : Closed Cap17Oracle.transition s221 := by
  apply certify 22 _ [s177,s176] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h177,h176⟩

def s222 : S := (62,[3,5,13,43,61],15)
theorem h222 : Closed Cap17Oracle.transition s222 := by
  apply certify 25 _ [s102,s101,s152,s221,s220,s219] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h102,h101,h152,h221,h220,h219⟩

def s223 : S := (1685504,[59,61,127,5503,16381,131071,524287,1685503],98)
theorem h223 : Closed Cap17Oracle.transition s223 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

end Cap17Nodes
