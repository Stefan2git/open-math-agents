import Cap17LocalOracle
import Cap17O85037e3178
import Cap17O85037e3180
import Cap17O85037e3182
import Cap17O85037e3183

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s336 : S := (524288,[11,31,103,127,1213,6121,8191,131071],71)
theorem h336 : Closed Cap17Oracle.transition s336 := by
  apply certify 18 _ [s323] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h323

def s337 : S := (379502,[11,31,103,127,1213,6121,8191,131071],71)
theorem h337 : Closed Cap17Oracle.transition s337 := by
  apply certify 17 _ [s336,s330,s328,s329,s335] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h336,h330,h328,h329,h335⟩

def s338 : S := (131072,[11,31,103,127,1213,6121,8191,131071],71)
theorem h338 : Closed Cap17Oracle.transition s338 := by
  apply certify 12 _ [s337] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h337

def s339 : S := (8192,[11,31,103,127,1213,6121],41)
theorem h339 : Closed Cap17Oracle.transition s339 := by
  apply certify 17 _ [s312,s314,s313] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h312,h314,h313⟩

end Cap17Nodes
