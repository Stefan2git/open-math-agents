import Cap17LocalOracle
import Cap17O85037e3169

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s280 : S := (7928,[13,43,47,127,313,7927],39)
theorem h280 : Closed Cap17Oracle.transition s280 := by
  apply certify 17 _ [s279] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h279

def s281 : S := (992,[13,43,47,127,313,991],36)
theorem h281 : Closed Cap17Oracle.transition s281 := by
  apply certify 19 _ [s277,s278,s280] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h277,h278,h280⟩

def s282 : S := (6008,[43,103,157,991,6007],38)
theorem h282 : Closed Cap17Oracle.transition s282 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s283 : S := (770048,[43,47,79,127,991,131071,210943,524287],84)
theorem h283 : Closed Cap17Oracle.transition s283 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

end Cap17Nodes
