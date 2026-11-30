import Seven257Restricted
import Seven257Post31BothG84
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s255 : S := (60902,[3,6143,8191,31231,60901],54)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h255 : ¬Seed257Restricted.possible {37,61} s255 := by
  apply Seed257Restricted.cut {37,61} 15 0x38aa8a28003cf280a20b8c2882e30a20a338c2882a0ad2a42a0a00e28ca300b3002a8000 _ [] (by decide +kernel)
  simp

def s256 : S := (31232,[3,37,61,823,6143,8191],44)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h256 : ¬Seed257Restricted.possible {37,61} s256 := by
  apply Seed257Restricted.cut {37,61} 16 0xe9a6389e2780a620c302a20e98320a388ce0d832388880e222200e79e0828893283a68800 _ [s254] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h254

def s257 : S := (374784,[3,37,61,823,24571,262111],51)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h257 : ¬Seed257Restricted.possible {37,61} s257 := by
  apply Seed257Restricted.cut {37,61} 15 0x38dc8ce3e029a22220e302ce0a2232800b8c0a288888e0ce02c0a28e0c8888e0f0e202a02e28080 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
