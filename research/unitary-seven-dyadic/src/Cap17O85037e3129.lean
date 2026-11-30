import Cap17LocalOracle
import Cap17O85037e3127
import Cap17O85037e3128

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s116 : S := (572312,[13,61,2503,5503,8191,131071,388111,524287],97)
theorem h116 : Closed Cap17Oracle.transition s116 := by
  apply certify 14 _ [s112,s111] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h112,h111⟩

def s117 : S := (524288,[13,61,2503,5503,8191,131071,388111,524287],97)
theorem h117 : Closed Cap17Oracle.transition s117 := by
  apply certify 18 _ [s116,s114,s113,s115] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h116,h114,h113,h115⟩

def s118 : S := (63963008,[13,2503,5503,8191,131071,1048573,6209773,63963007],122)
theorem h118 : Closed Cap17Oracle.transition s118 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s119 : S := (67108352,[13,2503,5503,131071,388111,524287,2096893,63963007],125)
theorem h119 : Closed Cap17Oracle.transition s119 := by
  apply certify 13 _ [] (by decide +kernel)
  simp

end Cap17Nodes
