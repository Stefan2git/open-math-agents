import Seven257Restricted
import Seven257Post31Only37G135
import Seven257Post31Only37G137
import Seven257Post31Only37G141
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s426 : S := (8192,[3,73,103,3967,6121],35)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h426 : ¬Seed257Restricted.possible {37,61} s426 := by
  apply Seed257Restricted.cut {37,61} 12 0xa78328a20a80e0692987c0e7839283378a2228840a23286929f0b00a2800 _ [s406,s407,s412] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h406,h407,h412⟩

def s427 : S := (7934,[3,73,103,6121,7933],36)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h427 : ¬Seed257Restricted.possible {37,61} s427 := by
  apply Seed257Restricted.cut {37,61} 13 0x38c9e69e82c72820e638298c338a0a1a5a270a628882a0a40028a286832c800a678a8204 _ [] (by decide +kernel)
  simp

def s428 : S := (6122,[3,73,103,3967,6121],35)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h428 : ¬Seed257Restricted.possible {37,61} s428 := by
  apply Seed257Restricted.cut {37,61} 17 0xa39b0f029e3228298a07a10398e262e080388a129e3c2da6038a28f068a0a23770e92900a82b0a0e00000 _ [s426,s425,s427] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h426,h425,h427⟩

end Seven257Post31Only37
