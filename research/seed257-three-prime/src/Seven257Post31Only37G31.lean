import Seven257Restricted
import Seven257Post31Only37G30
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s93 : S := (524288,[127,3967,6143,8191,9343,19861,131071,524287],104)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h93 : ¬Seed257Restricted.possible {37,61} s93 := by
  apply Seed257Restricted.cut {37,61} 16 0x288cf18f292938a1e333287399cb1cc0e32c78a27729828a20694a038a0038cce0a210 _ [] (by decide +kernel)
  simp

def s94 : S := (126944,[127,3967,6143,8191,9343,19861],68)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h94 : ¬Seed257Restricted.possible {37,61} s94 := by
  apply Seed257Restricted.cut {37,61} 14 0xe93838ce0e43e93ca13a438e03890e27380a63828038a00e3338c3c228830 _ [s93] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h93

def s95 : S := (9932,[127,3967,6143,8191,9343,9931],67)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h95 : ¬Seed257Restricted.possible {37,61} s95 := by
  apply Seed257Restricted.cut {37,61} 14 0x3e280a4f28f2c280a690a00f9cc3029e3a00e92a028a00a4a4a690288a08a20c38e0a0a20ca220c870 _ [s92,s94] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h92,h94⟩

end Seven257Post31Only37
