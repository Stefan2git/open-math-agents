import Seven257Restricted
import Seven257Post31Only37G144
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s435 : S := (9344,[73,103,383,6143,7927,8191],56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h435 : ¬Seed257Restricted.possible {37,61} s435 := by
  apply Seed257Restricted.cut {37,61} 14 0x2e9829a0e28c038cf280388cf280b804a7a00a2280a24a2282820e2220 _ [] (by decide +kernel)
  simp

def s436 : S := (6144,[73,103,383,991,6143],40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h436 : ¬Seed257Restricted.possible {37,61} s436 := by
  apply Seed257Restricted.cut {37,61} 15 0x298ca0cca868292da0e4c28892878a0a093800a2230b72a138ca128a0e139e0e0d8a03288388288280 _ [s435,s434] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h435,h434⟩

def s437 : S := (992,[3,73,103,383,991],29)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h437 : ¬Seed257Restricted.possible {37,61} s437 := by
  apply Seed257Restricted.cut {37,61} 16 0xe2788a1a7a003e9e0a2039c34e20a220e21a60a0a220e38a02a30282a0a0804 _ [s436] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h436

end Seven257Post31Only37
