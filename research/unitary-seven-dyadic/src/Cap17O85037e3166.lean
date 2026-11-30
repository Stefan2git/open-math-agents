import Cap17LocalOracle
import Cap17O85037e3161
import Cap17O85037e3163
import Cap17O85037e3164
import Cap17O85037e3165

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s264 : S := (1664,[13,31,43,47,127,313],31)
theorem h264 : Closed Cap17Oracle.transition s264 := by
  apply certify 21 _ [s255,s246,s254] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h255,h246,h254⟩

def s265 : S := (1118,[13,31,43,47,127,313],31)
theorem h265 : Closed Cap17Oracle.transition s265 := by
  apply certify 21 _ [s264,s258,s257,s256,s263] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h264,h258,h257,h256,h263⟩

def s266 : S := (340904,[13,47,8191,131071,318007,340903],72)
theorem h266 : Closed Cap17Oracle.transition s266 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s267 : S := (318008,[13,43,47,127,313,991,8191,131071],66)
theorem h267 : Closed Cap17Oracle.transition s267 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end Cap17Nodes
