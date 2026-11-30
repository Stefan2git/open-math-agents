import Cap17LocalOracle
import Cap17O85037e310
import Cap17O85037e311

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s8 : S := (391712,[43,127,223,487,8191,9343,131071,391711],87)
theorem h8 : Closed Cap17Oracle.transition s8 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s9 : S := (131072,[43,127,223,487,8191,9343,12241,131071],82)
theorem h9 : Closed Cap17Oracle.transition s9 := by
  apply certify 21 _ [s7,s8] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h7,h8⟩

def s10 : S := (9344,[43,73,127,223,487,6121,8191],57)
theorem h10 : Closed Cap17Oracle.transition s10 := by
  apply certify 23 _ [s1,s2,s5] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h1,h2,h5⟩

def s11 : S := (6278,[43,73,127,223,487,6121],44)
theorem h11 : Closed Cap17Oracle.transition s11 := by
  apply certify 24 _ [s10,s6,s9] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h10,h6,h9⟩

end Cap17Nodes
