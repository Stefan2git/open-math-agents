import Cap17LocalOracle
import Cap17O85037e3139

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s160 : S := (16382,[43,2503,4937,8191,15583],52)
theorem h160 : Closed Cap17Oracle.transition s160 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

def s161 : S := (2504,[3,43,487,823,2503],33)
theorem h161 : Closed Cap17Oracle.transition s161 := by
  apply certify 19 _ [s158,s159,s160] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h158,h159,h160⟩

def s162 : S := (16382,[43,61,313,8191,12241,13183],56)
theorem h162 : Closed Cap17Oracle.transition s162 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s163 : S := (16382,[61,103,313,5503,6121,8191],55)
theorem h163 : Closed Cap17Oracle.transition s163 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end Cap17Nodes
