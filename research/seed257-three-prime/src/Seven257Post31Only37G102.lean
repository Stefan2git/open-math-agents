import Seven257Restricted
import Seven257Post31Only37G101
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s306 : S := (240608,[31,8191,49141,97927,131071,240607],81)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h306 : ¬Seed257Restricted.possible {37,61} s306 := by
  apply Seed257Restricted.cut {37,61} 14 0xe23882e0e20e21f839200a63386dc28ca202e38cc398c0a7e0e30f00e38a43d388802928dca08390 _ [s305] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h305

def s307 : S := (4194272,[73,8191,49141,97927,210943,253951,1048573,4194271],125)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h307 : ¬Seed257Restricted.possible {37,61} s307 := by
  apply Seed257Restricted.cut {37,61} 15 0x3ce1ce0f8d388e230e2388838d0e72888a00e280e69c029e0e3800f838c3e80a20a228078e210e82830 _ [] (by decide +kernel)
  simp

def s308 : S := (6290048,[73,97927,210943,253951,524287,1048447,4194271,6290047],138)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h308 : ¬Seed257Restricted.possible {37,61} s308 := by
  apply Seed257Restricted.cut {37,61} 15 0x3898ce0a7929e4e29333290f82c4a20e78029e0a3800ffe8003e0e30fa0288288a0038ce0e33838c0e38800 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
