import Cap17LocalOracle
import Cap17O85037e3189

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s360 : S := (1214,[61,383,571,607],29)
theorem h360 : Closed Cap17Oracle.transition s360 := by
  apply certify 22 _ [s359] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h359

def s361 : S := (131072,[11,13,487,12241,19423,131071],57)
theorem h361 : Closed Cap17Oracle.transition s361 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s362 : S := (50648,[11,13,487,607,6121,8191],47)
theorem h362 : Closed Cap17Oracle.transition s362 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s363 : S := (8192,[11,13,487,607,6121],34)
theorem h363 : Closed Cap17Oracle.transition s363 := by
  apply certify 18 _ [s361] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h361

end Cap17Nodes
