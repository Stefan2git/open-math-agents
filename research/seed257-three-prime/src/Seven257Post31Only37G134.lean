import Seven257Restricted
import Seven257Post31Only37G130
import Seven257Post31Only37G133
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s402 : S := (13184,[73,103,3061,3967,6143,8191],58)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h402 : ¬Seed257Restricted.possible {37,61} s402 := by
  apply Seed257Restricted.cut {37,61} 15 0xa26399c298c372a02881a628282288338c8c8e2200e22232a00788a0a2120 _ [s392,s399,s401] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h392,h399,h401⟩

def s403 : S := (49142,[73,103,3061,7933,49141],49)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h403 : ¬Seed257Restricted.possible {37,61} s403 := by
  apply Seed257Restricted.cut {37,61} 14 0x2a08b86278a00a20a98398a0e3380692e08a60e320e3230388a038ca02868e09e270398c4 _ [] (by decide +kernel)
  simp

def s404 : S := (7934,[73,103,3061,3967,6143],45)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h404 : ¬Seed257Restricted.possible {37,61} s404 := by
  apply Seed257Restricted.cut {37,61} 13 0xb28288798a729ca0a00a2a0a8064a38dc38c38ccca4a632820a22400e36898828880 _ [s402] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h402

end Seven257Post31Only37
