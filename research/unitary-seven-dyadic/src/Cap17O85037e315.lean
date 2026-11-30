import Cap17LocalOracle
import Cap17O85037e314

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s20 : S := (131072,[43,1531,1783,8191,15583,18541],64)
theorem h20 : Closed Cap17Oracle.transition s20 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s21 : S := (18542,[43,73,127,1531,1783,8191,15583],63)
theorem h21 : Closed Cap17Oracle.transition s21 := by
  apply certify 24 _ [] (by decide +kernel)
  simp

def s22 : S := (16382,[43,73,127,1531,1783,15583,16381],64)
theorem h22 : Closed Cap17Oracle.transition s22 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s23 : S := (15584,[43,73,127,487,1531,1783,8191],58)
theorem h23 : Closed Cap17Oracle.transition s23 := by
  apply certify 22 _ [s18] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h18

end Cap17Nodes
