import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s117 : S := (196584,[127,383,1951,61561,131071,196583],73)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h117 : ¬Seed257Restricted.possible {37,61} s117 := by
  apply Seed257Restricted.cut {37,61} 14 0x3e630a281a25f8282882888388a06973e03a0dce20298e0ca630a281a2430 _ [] (by decide +kernel)
  simp

def s118 : S := (195072,[383,1951,8191,61561,131071,195071],79)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h118 : ¬Seed257Restricted.possible {37,61} s118 := by
  apply Seed257Restricted.cut {37,61} 14 0x38c99a389392232770a6370a2878a1f38e3029ca030c3e0e24e23603a60a4a61a637038880 _ [] (by decide +kernel)
  simp

def s119 : S := (524222,[3,127,383,1951,123121,524221],60)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h119 : ¬Seed257Restricted.possible {37,61} s119 := by
  apply Seed257Restricted.cut {37,61} 12 0x29e20a63a9038a280a80298a28a600aa00a8280689b38293ca000e3988e683300 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
