import Cap17LocalOracle
import Cap17O85037e3125

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s104 : S := (9932,[43,61,127,2503,8191,9931],52)
theorem h104 : Closed Cap17Oracle.transition s104 := by
  apply certify 18 _ [s103] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h103

def s105 : S := (2147477504,[13,61,2503,5503,1048447,397425151,1073733343,2147477503],139)
theorem h105 : Closed Cap17Oracle.transition s105 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s106 : S := (1073733344,[13,61,2503,5503,1048447,1048573,397425151,1073733343],128)
theorem h106 : Closed Cap17Oracle.transition s106 := by
  apply certify 16 _ [s105] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h105

def s107 : S := (397425152,[13,61,2503,5503,776221,1048447,1048573,33554167],114)
theorem h107 : Closed Cap17Oracle.transition s107 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end Cap17Nodes
