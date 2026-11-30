import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s345 : S := (253952,[31,6143,8191,12241,13183,149503],71)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h345 : ¬Seed257Restricted.possible {37,61} s345 := by
  apply Seed257Restricted.cut {37,61} 14 0x3a286f23300a286982a0ca6902a68280a838ca00b00a7828cc28cca630ce60e30a20e33028a038888e3080 _ [] (by decide +kernel)
  simp

def s346 : S := (4194272,[31,73,6143,13183,524287,783421,2096893,4194271],115)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h346 : ¬Seed257Restricted.possible {37,61} s346 := by
  apply Seed257Restricted.cut {37,61} 12 0x3a288783fa02a068d4f80e282800a9a03e0e728288029a0a0a220e3288a000 _ [] (by decide +kernel)
  simp

def s347 : S := (1572608,[31,73,13183,131071,524287,783421,1048447,1572607],117)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h347 : ¬Seed257Restricted.possible {37,61} s347 := by
  apply Seed257Restricted.cut {37,61} 16 0x39ce379cc839cde333833892e30f32838c4f38898c290a4e23387000e7f028a20a2810 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
