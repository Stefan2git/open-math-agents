import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s48 : S := (1048448,[127,223,991,5503,131071,149503,524287,770047,1048447],126)
theorem h48 : Closed Cap17Oracle.transition s48 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s49 : S := (1048574,[127,223,5503,131071,149503,745231,1048447,1048573],117)
theorem h49 : Closed Cap17Oracle.transition s49 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s50 : S := (745232,[47,127,223,991,5503,8191,131071,149503,524287],105)
theorem h50 : Closed Cap17Oracle.transition s50 := by
  apply certify 18 _ [s48] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h48

def s51 : S := (149504,[47,127,223,991,5503,8191,131071,149503],86)
theorem h51 : Closed Cap17Oracle.transition s51 := by
  apply certify 16 _ [s50,s49] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h50,h49⟩

end Cap17Nodes
