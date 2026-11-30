import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s9 : S := (4194272,[751,1663,8191,15607,24481,131071,308101,524287],112)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h9 : ¬Seed257Restricted.possible {37,61} s9 := by
  apply Seed257Restricted.cut {37,61} 15 0x298ca637ce00f8288338cc1f838cc38dc38d8ca63280a30e30e30398a206890e38287380e2280 _ [] (by decide +kernel)
  simp

def s10 : S := (524288,[751,1663,8191,15607,24481,131071,308101,524287],112)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h10 : ¬Seed257Restricted.possible {37,61} s10 := by
  apply Seed257Restricted.cut {37,61} 13 0xe9a360a439e0a20b938ca0a21289a40e333838ce00e9833a00e693e80f038b0a0a000 _ [s9] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h9

def s11 : S := (9859232,[1663,8191,24481,131071,499423,6152191,9859231],116)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h11 : ¬Seed257Restricted.possible {37,61} s11 := by
  apply Seed257Restricted.cut {37,61} 12 0x38e31e8770b82882929939ce038f338cc0e4a4a7ce038e31dc298a00a22862983f28380e338028ca0e000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
