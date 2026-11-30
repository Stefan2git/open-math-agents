import Seven257Restricted
import Seven257Post31BothG22
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s69 : S := (6144,[3,37,61,383,3301],29)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h69 : ¬Seed257Restricted.possible {37,61} s69 := by
  apply Seed257Restricted.cut {37,61} 14 0x3a0ca23260e782880e328380e3280a220e22828208a222820 _ [] (by decide +kernel)
  simp

def s70 : S := (4514,[3,383,3301,4513],30)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h70 : ¬Seed257Restricted.possible {37,61} s70 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e0e0e72282820ea212a218398d88a0f029e60a224ce0a0e280a030 _ [] (by decide +kernel)
  simp

def s71 : S := (3302,[3,37,61,383,3301],29)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h71 : ¬Seed257Restricted.possible {37,61} s71 := by
  apply Seed257Restricted.cut {37,61} 22 0xe3698da60a038da432888333828288288a0a2028288080 _ [s69,s68,s70] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h69,h68,h70⟩

end Seven257Post31Both
