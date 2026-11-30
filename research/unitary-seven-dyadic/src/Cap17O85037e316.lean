import Cap17LocalOracle
import Cap17O85037e312
import Cap17O85037e313
import Cap17O85037e314
import Cap17O85037e315

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s24 : S := (48992,[43,127,487,1783,8191,9343,48991],70)
theorem h24 : Closed Cap17Oracle.transition s24 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s25 : S := (9344,[43,127,487,1531,1783,8191,9343],65)
theorem h25 : Closed Cap17Oracle.transition s25 := by
  apply certify 15 _ [s24] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h24

def s26 : S := (5504,[43,73,127,487,1531,1783],45)
theorem h26 : Closed Cap17Oracle.transition s26 := by
  apply certify 21 _ [s23,s21,s20,s19,s22,s25] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h23,h21,h20,h19,h22,h25⟩

def s27 : S := (1784,[43,73,127,223,487,1531],42)
theorem h27 : Closed Cap17Oracle.transition s27 := by
  apply certify 19 _ [s11,s12,s17] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h11,h12,h17⟩

end Cap17Nodes
