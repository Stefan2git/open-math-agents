import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s309 : S := (210944,[61,6007,8191,12241,155383,210943],76)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h309 : ¬Seed257Restricted.possible {37,61} s309 := by
  apply Seed257Restricted.cut {37,61} 12 0x398ca22808f99c39a670a280ce3200e67e03888398ce3280a260e0a220c38cc8c0 _ [] (by decide +kernel)
  simp

def s310 : S := (4194272,[61,103,6007,19423,391711,524221,1048573,4194271],115)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h310 : ¬Seed257Restricted.possible {37,61} s310 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e0a4a24e79e224e32713898a1a43f8d0f8392980b8c2e34f838c38c0e738c0388a0a2828288102a1e86900 _ [] (by decide +kernel)
  simp

def s311 : S := (524222,[61,103,6007,19423,131071,391711,524221],90)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h311 : ¬Seed257Restricted.possible {37,61} s311 := by
  apply Seed257Restricted.cut {37,61} 13 0xf829e3429a028ac00f83f8e10be2843f002a1298e24a20390e623328230 _ [s310] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h310

end Seven257Post31Only61
