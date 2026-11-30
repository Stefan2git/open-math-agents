import Seven257Restricted
import Seven257Post31BothG2
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s9 : S := (249728,[13,761,3547,8191,131071,249727],69)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h9 : ¬Seed257Restricted.possible {37,61} s9 := by
  apply Seed257Restricted.cut {37,61} 14 0x3988ca80a638ce18e0cce6287233a02988e21a3694a697029dca0038dec0e2280e320b04 _ [] (by decide +kernel)
  simp

def s10 : S := (888,[13,61,761,887],25)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h10 : ¬Seed257Restricted.possible {37,61} s10 := by
  apply Seed257Restricted.cut {37,61} 19 0x398e24a689fc2d829b0a20e0a02843e0e20e30e2280a20e22820a220a880d0a6833883228883288038289380 _ [s8,s9] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h8,h9⟩

def s11 : S := (524288,[1663,8191,23371,24571,131071,150343,524287],102)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h11 : ¬Seed257Restricted.possible {37,61} s11 := by
  apply Seed257Restricted.cut {37,61} 12 0x29a26280e378dce1c0e363e0e029cce4e60a20e0398a00e6988a0e038e0a4a60e0e0398a0388cce0e00 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
