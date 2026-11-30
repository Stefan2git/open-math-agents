import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s80 : S := (1722752,[13,127,487,6121,131071,524221,1048573,1722751],105)
theorem h80 : Closed Cap17Oracle.transition s80 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s81 : S := (67108352,[13,43,313,487,131071,524221,1048573,1554733],99)
theorem h81 : Closed Cap17Oracle.transition s81 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s82 : S := (1554734,[13,43,127,313,487,6121,131071,524221,1048573],98)
theorem h82 : Closed Cap17Oracle.transition s82 := by
  apply certify 17 _ [s80] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h80

def s83 : S := (810368,[13,43,127,313,487,6121,131071,524221,524287],97)
theorem h83 : Closed Cap17Oracle.transition s83 := by
  apply certify 15 _ [s82,s81] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h82,h81⟩

end Cap17Nodes
