import Seven257Restricted
import Seven257Post31Only37G120
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s363 : S := (210944,[31,6121,8191,9343,24571,131071,210943],89)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h363 : ¬Seed257Restricted.possible {37,61} s363 := by
  apply Seed257Restricted.cut {37,61} 14 0xfe0ca0e638830c298cce03888829ce220e20e0c388e208f20288888c0 _ [s362] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h362

def s364 : S := (63488,[103,6121,8191,9343,24571,63487],72)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h364 : ¬Seed257Restricted.possible {37,61} s364 := by
  apply Seed257Restricted.cut {37,61} 11 0x289e80e8838a1f3028938a3038a60e24c0ff80a78298cc0a2228139a228780e30e8288280e3240 _ [] (by decide +kernel)
  simp

def s365 : S := (783488,[31,103,6121,8191,9343,49141,524287],81)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h365 : ¬Seed257Restricted.possible {37,61} s365 := by
  apply Seed257Restricted.cut {37,61} 13 0x2a4e79a0a81e28703a78e1ce00e3c1a82840a78982dce00a72982880 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
