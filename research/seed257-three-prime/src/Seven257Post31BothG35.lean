import Seven257Restricted
import Seven257Post31BothG34
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s105 : S := (131072,[3,127,1951,8191,30781,98047,131071],77)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h105 : ¬Seed257Restricted.possible {37,61} s105 := by
  apply Seed257Restricted.cut {37,61} 13 0xe623e233243a2224e2723203a24e60e638e28a002a802b80a802b0a12a80b0a8280b2400 _ [s104] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h104

def s106 : S := (195072,[3,127,383,1951,8191,61561],53)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h106 : ¬Seed257Restricted.possible {37,61} s106 := by
  apply Seed257Restricted.cut {37,61} 13 0x3888cf83e0a3a03c02a028e380a028a2880a0a82802a0ca202a80a0a820a822880a2200 _ [] (by decide +kernel)
  simp

def s107 : S := (780288,[3,127,383,1951,8191,131071,492487,524287],92)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h107 : ¬Seed257Restricted.possible {37,61} s107 := by
  apply Seed257Restricted.cut {37,61} 19 0x3e630e383a03f80e938288288c688a14289d328380e380f30e30a20e282828a028e0280 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
