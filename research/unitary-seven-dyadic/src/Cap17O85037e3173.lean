import Cap17LocalOracle
import Cap17O85037e3172

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s292 : S := (405782,[13,43,79,6007,15607,16381,131071],69)
theorem h292 : Closed Cap17Oracle.transition s292 := by
  apply certify 19 _ [s291] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h291

def s293 : S := (1952,[13,43,79,751,1951],32)
theorem h293 : Closed Cap17Oracle.transition s293 := by
  apply certify 24 _ [s292] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h292

def s294 : S := (1118,[13,43,61,79,751],27)
theorem h294 : Closed Cap17Oracle.transition s294 := by
  apply certify 20 _ [s293] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h293

def s295 : S := (39104,[13,43,47,79,8191,15583],44)
theorem h295 : Closed Cap17Oracle.transition s295 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

end Cap17Nodes
