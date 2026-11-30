import Cap17LocalOracle
import Cap17O85037e3155

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s224 : S := (15494,[59,61,127,823,5503,8191],50)
theorem h224 : Closed Cap17Oracle.transition s224 := by
  apply certify 17 _ [s223] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h223

def s225 : S := (572312,[13,47,127,5503,7933,160183,524221,524287],93)
theorem h225 : Closed Cap17Oracle.transition s225 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

def s226 : S := (262112,[13,47,127,5503,7933,160183,262111],73)
theorem h226 : Closed Cap17Oracle.transition s226 := by
  apply certify 15 _ [s225] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h225

def s227 : S := (572312,[47,127,7933,8191,20023,131071,524287,572311],104)
theorem h227 : Closed Cap17Oracle.transition s227 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

end Cap17Nodes
