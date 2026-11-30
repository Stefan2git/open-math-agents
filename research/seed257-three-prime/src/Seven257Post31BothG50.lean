import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s150 : S := (72224,[3,37,61,127,383,1663,8191],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h150 : ¬Seed257Restricted.possible {37,61} s150 := by
  apply Seed257Restricted.cut {37,61} 17 0x38d8a0a08e221a60a48a20e23833880b0a20a220eaa020282a80b00 _ [] (by decide +kernel)
  simp

def s151 : S := (524288,[37,61,1663,8191,48767,98047,131071,524287],99)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h151 : ¬Seed257Restricted.possible {37,61} s151 := by
  apply Seed257Restricted.cut {37,61} 13 0x29a60e3a60e0c338939ce0c0e33cca6388690e30288e23038ce0a028ca00a6288898c3938c83838cc1 _ [] (by decide +kernel)
  simp

def s152 : S := (48768,[37,61,383,1663,8191,48767],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h152 : ¬Seed257Restricted.possible {37,61} s152 := by
  apply Seed257Restricted.cut {37,61} 12 0xf838389a373982880c38cc938898a3630e3281e23838288203ca4e18e20a6220a038dca2308f20f220a0c0 _ [s151] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h151

end Seven257Post31Both
