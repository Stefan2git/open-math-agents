import Cap17LocalOracle
import Cap17O85037e3111
import Cap17O85037e3112

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s52 : S := (7928,[47,73,127,223,991,5503],45)
theorem h52 : Closed Cap17Oracle.transition s52 := by
  apply certify 18 _ [s51] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h51

def s53 : S := (5504,[43,47,73,127,223,991],38)
theorem h53 : Closed Cap17Oracle.transition s53 := by
  apply certify 22 _ [s47,s46] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h47,h46⟩

def s54 : S := (6008,[37,127,853,5503,6007],43)
theorem h54 : Closed Cap17Oracle.transition s54 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s55 : S := (3182,[127,751,853,3181],34)
theorem h55 : Closed Cap17Oracle.transition s55 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

end Cap17Nodes
