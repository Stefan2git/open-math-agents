import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s27 : S := (16382,[73,127,1663,6143,7927,8191,12241],72)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h27 : ¬Seed257Restricted.possible {37,61} s27 := by
  apply Seed257Restricted.cut {37,61} 25 0x3ce34e673879298388691e0e4e0a630a20e22830a2208e20c9c8e20a222880 _ [] (by decide +kernel)
  simp

def s28 : S := (524288,[127,1663,7927,8191,9343,49141,391711],87)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h28 : ¬Seed257Restricted.possible {37,61} s28 := by
  apply Seed257Restricted.cut {37,61} 14 0x3e30e2369a828880e9a4882ca18a0ce203c00f882e00a288a02a20380 _ [] (by decide +kernel)
  simp

def s29 : S := (391712,[127,1663,7927,8191,9343,12241,49141],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h29 : ¬Seed257Restricted.possible {37,61} s29 := by
  apply Seed257Restricted.cut {37,61} 12 0x3f8a00e233a20e0f300e38ce32803e28800a288a03e302e80a800a82c2a0b038e00a2820 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
