import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s96 : S := (1689608,[61,191,607,751,16381,1048573,1689607],83)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h96 : ¬Seed257Restricted.possible {37,61} s96 := by
  apply Seed257Restricted.cut {37,61} 12 0x38ce38a282886d286a5a48028a0e693880fa8042a4ce300 _ [] (by decide +kernel)
  simp

def s97 : S := (1270532,[61,127,607,751,16381,1048573,1270531],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h97 : ¬Seed257Restricted.possible {37,61} s97 := by
  apply Seed257Restricted.cut {37,61} 13 0x29ce0a338286f90b393289800a6283c3880a6283838c38a028323888a0a04e278a0e0e218a03cf82f28a0000 _ [] (by decide +kernel)
  simp

def s98 : S := (12984704,[61,127,607,1663,16381,524287,573763],81)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h98 : ¬Seed257Restricted.possible {37,61} s98 := by
  apply Seed257Restricted.cut {37,61} 13 0x2a80b98a038a0e388c3a0a069f0a4298a60e8038cc8e0a380e82a0000e3838a0a8a0a28000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
