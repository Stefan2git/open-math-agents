import Seven257Restricted
import Seven257Post31Only61G63
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s192 : S := (288384,[61,127,1663,9661,131071,262111,288383],86)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h192 : ¬Seed257Restricted.possible {37,61} s192 := by
  apply Seed257Restricted.cut {37,61} 14 0xb83a0a20692938de2802889f439f4a039f4a0e03938ce080 _ [s191] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h191

def s193 : S := (4194272,[61,751,1663,9661,195071,524221,1048573,4194271],114)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h193 : ¬Seed257Restricted.possible {37,61} s193 := by
  apply Seed257Restricted.cut {37,61} 14 0x38e77290ca69a2869e70f8e303a60a638000e8a00a28038e2840 _ [] (by decide +kernel)
  simp

def s194 : S := (1048574,[61,751,1663,9661,131071,195071,524221,524287],108)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h194 : ¬Seed257Restricted.possible {37,61} s194 := by
  apply Seed257Restricted.cut {37,61} 13 0x3ce24f398c0a6733e30e60a230298a4ca230e228029cce0e1ce0a20e00a88832a084 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
