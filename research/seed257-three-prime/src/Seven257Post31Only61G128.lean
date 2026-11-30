import Seven257Restricted
import Seven257Post31Only61G127
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s384 : S := (499712,[61,47,103,49141,154591,262111],65)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h384 : ¬Seed257Restricted.possible {37,61} s384 := by
  apply Seed257Restricted.cut {37,61} 12 0xf3c3a80e828a32800e32870389aa280388a20a1380e2882892828a18a080388a00 _ [s383] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h383

def s385 : S := (262112,[61,47,103,8191,49141,154591],60)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h385 : ¬Seed257Restricted.possible {37,61} s385 := by
  apply Seed257Restricted.cut {37,61} 17 0xfc2b280e0a203ce6888980e8f82a0c0c28c33a0b830e224a226028c0a373833880a2200 _ [s382] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h382

def s386 : S := (499712,[61,47,8191,49141,154591,210943],71)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h386 : ¬Seed257Restricted.possible {37,61} s386 := by
  apply Seed257Restricted.cut {37,61} 17 0x38e728e3028a0a0a20388699ca30a60e1f8a218cc833cd38ca0a093800a2883e226029ce0c3e0e2630a0e00 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
