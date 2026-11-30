import Cap17LocalOracle
import Cap17O85037e3138

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s156 : S := (160184,[43,823,8191,15583,24571,131071,160183],87)
theorem h156 : Closed Cap17Oracle.transition s156 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s157 : S := (16382,[43,823,2503,6143,8191,15583],62)
theorem h157 : Closed Cap17Oracle.transition s157 := by
  apply certify 16 _ [s155,s156] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h155,h156⟩

def s158 : S := (5844,[3,43,487,823,2503],33)
theorem h158 : Closed Cap17Oracle.transition s158 := by
  apply certify 23 _ [s157] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h157

def s159 : S := (6144,[3,487,823,2503,5503],40)
theorem h159 : Closed Cap17Oracle.transition s159 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

end Cap17Nodes
