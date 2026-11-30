import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s351 : S := (262112,[31,73,6143,12241,13183,131071,262111],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h351 : ¬Seed257Restricted.possible {37,61} s351 := by
  apply Seed257Restricted.cut {37,61} 15 0x3d8e679f628428ca0e19a2669b828c0e4fa43928a0330e7873800e223c00 _ [] (by decide +kernel)
  simp

def s352 : S := (1048574,[73,6143,8191,12241,13183,131071,253951,1048573],110)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h352 : ¬Seed257Restricted.possible {37,61} s352 := by
  apply Seed257Restricted.cut {37,61} 11 0x3f83398c0a7a0388a0398ca0e01a7a70ca0388c298ce0e078890 _ [] (by decide +kernel)
  simp

def s353 : S := (25161728,[73,6143,12241,13183,131071,2096893,8126431,16777183],127)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h353 : ¬Seed257Restricted.possible {37,61} s353 := by
  apply Seed257Restricted.cut {37,61} 14 0x3e38f8c800e38389ca0a39e0e3213d38300a638ce13e038ce37330e300a78a029e4a4e60a20288ca200 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
