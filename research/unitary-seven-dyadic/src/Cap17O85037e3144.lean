import Cap17LocalOracle
import Cap17O85037e3138
import Cap17O85037e3141
import Cap17O85037e3142
import Cap17O85037e3143

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s176 : S := (131072,[61,257,8191,13183,40063,131071],69)
theorem h176 : Closed Cap17Oracle.transition s176 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s177 : S := (258,[3,43,61,103,157],23)
theorem h177 : Closed Cap17Oracle.transition s177 := by
  apply certify 26 _ [s154,s175,s171,s166,s165,s170,s174] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h154,h175,h171,h166,h165,h170,h174⟩

def s178 : S := (1048574,[43,79,127,823,12241,15607,16381,131071,1048573],103)
theorem h178 : Closed Cap17Oracle.transition s178 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s179 : S := (524288,[43,79,127,823,12241,16381,131071,499423],88)
theorem h179 : Closed Cap17Oracle.transition s179 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

end Cap17Nodes
