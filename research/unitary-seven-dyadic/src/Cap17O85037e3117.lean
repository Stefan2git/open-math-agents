import Cap17LocalOracle
import Cap17O85037e3116

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s68 : S := (144848,[11,47,61,127,157,823,16381],49)
theorem h68 : Closed Cap17Oracle.transition s68 := by
  apply certify 18 _ [s67] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h67

def s69 : S := (15494,[11,47,61,127,157,823,8191],48)
theorem h69 : Closed Cap17Oracle.transition s69 := by
  apply certify 16 _ [s66,s68] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h66,h68⟩

def s70 : S := (824,[11,47,61,127,157,823],35)
theorem h70 : Closed Cap17Oracle.transition s70 := by
  apply certify 16 _ [s69] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h69

def s71 : S := (26162,[11,61,157,751,26161],37)
theorem h71 : Closed Cap17Oracle.transition s71 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

end Cap17Nodes
