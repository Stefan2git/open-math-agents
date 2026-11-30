import Seven257Restricted
import Seven257Post31Only61G127
import Seven257Post31Only61G129
import Seven257Post31Only61G134
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s405 : S := (49142,[61,47,103,4831,8191,49141],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h405 : ¬Seed257Restricted.possible {37,61} s405 := by
  apply Seed257Restricted.cut {37,61} 12 0x388da4a20a09b983a82828c2ca0a8280000b828893e228980a30a2200fccf8a0288203e60e822880e222000 _ [s381,s387,s404,s403] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h381,h387,h404,h403⟩

def s406 : S := (499712,[61,47,6143,16381,154591,210943],69)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h406 : ¬Seed257Restricted.possible {37,61} s406 := by
  apply Seed257Restricted.cut {37,61} 15 0x2fa7800a28a038a20a13ca220a0fe02e0a9e802a738c00a2e80ac000fc2c928cd0e62800b8728328880 _ [] (by decide +kernel)
  simp

def s407 : S := (154592,[61,47,103,6143,16381,154591],58)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h407 : ¬Seed257Restricted.possible {37,61} s407 := by
  apply Seed257Restricted.cut {37,61} 13 0xa33823892a4f8a0288a00a70a3039e3e0ce00a60a24b8a0728338820e83388388c2838a20a000 _ [s406] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h406

end Seven257Post31Only61
