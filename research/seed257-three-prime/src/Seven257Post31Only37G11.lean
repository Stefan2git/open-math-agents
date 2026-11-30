import Seven257Restricted
import Seven257Post31Only37G8
import Seven257Post31Only37G9
import Seven257Post31Only37G10
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s33 : S := (7928,[73,127,1663,6121,6143,7927],58)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h33 : ¬Seed257Restricted.possible {37,61} s33 := by
  apply Seed257Restricted.cut {37,61} 17 0x2a0a80a82a00f3c084a6230e7a0a1ce0e1f9a03ca0e0a231290a24e3282360c028c0a22880 _ [s27,s26,s32,s31] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h27,h26,h32,h31⟩

def s34 : S := (131072,[13,6091,7927,8191,9343,12241,131071],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h34 : ¬Seed257Restricted.possible {37,61} s34 := by
  apply Seed257Restricted.cut {37,61} 15 0x2ce0e2281ca2372888a00ec1a2378e129a0e21e37a682039290e8038e2880a8029929e20e2a1dca0c00 _ [] (by decide +kernel)
  simp

def s35 : S := (97928,[13,6091,7927,8191,9343,12241],65)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h35 : ¬Seed257Restricted.possible {37,61} s35 := by
  apply Seed257Restricted.cut {37,61} 13 0xa7a69882c0a32a18ce0a02028a1b80e9e03880f82882838880e3332e082828800 _ [s34] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h34

end Seven257Post31Only37
