import Seven257Restricted
import Seven257Post31Only61G118
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s357 : S := (48992,[47,103,487,8191,19423,48991],60)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h357 : ¬Seed257Restricted.possible {37,61} s357 := by
  apply Seed257Restricted.cut {37,61} 13 0xb8e0a220d2a0f829e80a20398e230a0e3200e888a20e0ca200388c8f88cc2801 _ [s356] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h356

def s358 : S := (262112,[47,103,607,15583,131071,195967,262111],84)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h358 : ¬Seed257Restricted.possible {37,61} s358 := by
  apply Seed257Restricted.cut {37,61} 16 0x29fca2202a00e0cce320f98f3398c0ec3c0398ca038e270e30e83280e039e783884a4e08ce0a20b20ce2200 _ [] (by decide +kernel)
  simp

def s359 : S := (524288,[47,103,607,8191,15583,48991,524287],79)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h359 : ¬Seed257Restricted.possible {37,61} s359 := by
  apply Seed257Restricted.cut {37,61} 14 0x298ca1b38c28c0b8e0a20e1cb0b3038d8ca0e8f328682a80a0a20029b403a0a20e31cecd0e69a0ea040b3c00 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
