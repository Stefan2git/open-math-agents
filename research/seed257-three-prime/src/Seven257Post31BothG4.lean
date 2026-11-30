import Seven257Restricted
import Seven257Post31BothG3
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s12 : S := (16382,[1663,5843,6143,8191,9397],58)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h12 : ¬Seed257Restricted.possible {37,61} s12 := by
  apply Seed257Restricted.cut {37,61} 15 0xa7e0e289838d8e4e693800a222338138ca08e20c38ce08a220c848a2282820a220 _ [s11] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h11

def s13 : S := (5844,[3,37,127,1663,5843],33)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h13 : ¬Seed257Restricted.possible {37,61} s13 := by
  apply Seed257Restricted.cut {37,61} 18 0xa28ca038e0a24a60a3438de37980f38288690e362828869380a21c8e2200e2230a20a238a080 _ [s12] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h12

def s14 : S := (1572512,[15583,49141,123127,131071,194911,524287,1048447],116)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h14 : ¬Seed257Restricted.possible {37,61} s14 := by
  apply Seed257Restricted.cut {37,61} 13 0x29f0e30ce60e738398ca03a4ce1e270a630c0f8cd8c388a0328838880e27828838c3382888380 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
