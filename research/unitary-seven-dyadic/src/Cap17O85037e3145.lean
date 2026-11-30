import Cap17LocalOracle
import Cap17O85037e3144

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s180 : S := (499424,[43,79,127,823,12241,15607,16381,131071],83)
theorem h180 : Closed Cap17Oracle.transition s180 := by
  apply certify 18 _ [s178] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h178

def s181 : S := (391712,[43,79,127,823,15607,16381,131071,391711],88)
theorem h181 : Closed Cap17Oracle.transition s181 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s182 : S := (283112,[43,79,127,823,12241,15607,16381,131071],83)
theorem h182 : Closed Cap17Oracle.transition s182 := by
  apply certify 17 _ [s180,s179,s181] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h180,h179,h181⟩

def s183 : S := (16382,[43,79,127,823,12241,15607,16381],66)
theorem h183 : Closed Cap17Oracle.transition s183 := by
  apply certify 17 _ [s182] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h182

end Cap17Nodes
