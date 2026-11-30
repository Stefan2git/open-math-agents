import Cap17LocalOracle
import Cap17O85037e3126

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s108 : S := (33554168,[13,61,2503,5503,776221,1048447,1048573,4194271],111)
theorem h108 : Closed Cap17Oracle.transition s108 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s109 : S := (31981568,[13,2503,5503,776221,1048447,1048573,4194271,31981567],130)
theorem h109 : Closed Cap17Oracle.transition s109 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

def s110 : S := (1048574,[13,61,2503,5503,131071,776221,1048447,1048573],106)
theorem h110 : Closed Cap17Oracle.transition s110 := by
  apply certify 17 _ [s108,s107,s106,s109] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h108,h107,h106,h109⟩

def s111 : S := (851864,[13,61,2503,5503,8191,131071,524287,776221],98)
theorem h111 : Closed Cap17Oracle.transition s111 := by
  apply certify 18 _ [s110] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h110

end Cap17Nodes
