import Seven257Restricted
import Seven257Post31Only61G104
import Seven257Post31Only61G106
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s321 : S := (155384,[61,103,6007,8191,12241,19423,131071],79)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h321 : ¬Seed257Restricted.possible {37,61} s321 := by
  apply Seed257Restricted.cut {37,61} 17 0x2e328384e0a631e30f29e0a31e30a4a69e0e3039ce0a0393003e22630e330e0e320e20a2230ce22220e200 _ [s313,s314] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h313,h314⟩

def s322 : S := (131072,[61,103,6007,8191,12241,19423,131071],79)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h322 : ¬Seed257Restricted.possible {37,61} s322 := by
  apply Seed257Restricted.cut {37,61} 15 0x388ce1ca0e2728a3280a80ac0a1c3a63ce1e48a200a84a0e32838b01e3e20e03982880000 _ [s321,s320,s318,s319] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h321,h320,h318,h319⟩

def s323 : S := (155384,[61,103,6007,8191,19423,97927],65)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h323 : ¬Seed257Restricted.possible {37,61} s323 := by
  apply Seed257Restricted.cut {37,61} 13 0x298a1a6688298a1e0e080a289e91e0c3f3c38a04e37a40a2a800e2608e220388880 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
