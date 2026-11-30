import Cap17LocalOracle
import Cap17O85037e3110
import Cap17O85037e3111
import Cap17O85037e3113
import Cap17O85037e3114

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s60 : S := (31232,[37,61,127,601,751,8191],46)
theorem h60 : Closed Cap17Oracle.transition s60 := by
  apply certify 20 _ [s59] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h59

def s61 : S := (752,[37,61,127,601,751],33)
theorem h61 : Closed Cap17Oracle.transition s61 := by
  apply certify 24 _ [s60] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h60

def s62 : S := (488,[7,37,43,47,61,127],28)
theorem h62 : Closed Cap17Oracle.transition s62 := by
  apply certify 22 _ [s56,s54,s55,s57,s61] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h56,h54,h55,h57,h61⟩

def s63 : S := (62,[7,31,37,43,47],20)
theorem h63 : Closed Cap17Oracle.transition s63 := by
  apply certify 22 _ [s42,s45,s53,s52] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h42,h45,h53,h52⟩

end Cap17Nodes
