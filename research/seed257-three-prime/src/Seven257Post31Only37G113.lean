import Seven257Restricted
import Seven257Post31Only37G112
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s339 : S := (97928,[31,73,103,6143,16381,97927],57)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h339 : ¬Seed257Restricted.possible {37,61} s339 := by
  apply Seed257Restricted.cut {37,61} 12 0xa6339838829299e2328878d8c238e0800f2888328c38e800 _ [s338] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h338

def s340 : S := (33548288,[73,103,16381,63487,131071,524287,1572607,6267367],118)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h340 : ¬Seed257Restricted.possible {37,61} s340 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e2a078e0a6328802892880f8333f3280e24ce2333833806a13e80ae00a2800 _ [] (by decide +kernel)
  simp

def s341 : S := (240608,[73,103,6143,12241,16381,63487,131071],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h341 : ¬Seed257Restricted.possible {37,61} s341 := by
  apply Seed257Restricted.cut {37,61} 15 0xe78ccea43a4a0028a0a38c03a7880e288800a28284e24e3798e660398a00a637283380e2282883820 _ [s340] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h340

end Seven257Post31Only37
