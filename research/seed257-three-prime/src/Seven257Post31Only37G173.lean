import Seven257Restricted
import Seven257Post31Only37G165
import Seven257Post31Only37G171
import Seven257Post31Only37G172
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s519 : S := (32,[3,3,13,31,37],13)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h519 : ¬Seed257Restricted.possible {37,61} s519 := by
  apply Seed257Restricted.cut {37,61} 14 0xe226928288a069a4a1a228880a2328a28ca00003a1a22268c6829e1ce080a34a63323886a028a07200 _ [s497,s515,s518] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h497,h515,h518⟩

theorem closed : ¬Seed257Restricted.possible {37,61} (32,[3,3,13,31,37],13) := h519
#print axioms closed
end Seven257Post31Only37
