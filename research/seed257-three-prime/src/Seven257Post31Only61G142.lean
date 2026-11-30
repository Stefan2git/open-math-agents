import Seven257Restricted
import Seven257Post31Only61G0
import Seven257Post31Only61G97
import Seven257Post31Only61G98
import Seven257Post31Only61G141
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s426 : S := (48,[3,13,19,61,47],17)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h426 : ¬Seed257Restricted.possible {37,61} s426 := by
  apply Seed257Restricted.cut {37,61} 17 0xe689287898e20ce232a80b0ac202a8200a881a78a1e840289a228288a000a40 _ [s294,s293,s425] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h294,h293,h425⟩

def s427 : S := (32,[3,3,13,19,61],13)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h427 : ¬Seed257Restricted.possible {37,61} s427 := by
  apply Seed257Restricted.cut {37,61} 12 0x29e880a0e32a0a0288a03a0a28028e00a8228a80a2a00a28000 _ [s0,s426] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h0,h426⟩

theorem closed : ¬Seed257Restricted.possible {37,61} (32,[3,3,13,19,61],13) := h427
#print axioms closed
end Seven257Post31Only61
