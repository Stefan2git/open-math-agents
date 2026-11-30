import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s315 : S := (210944,[73,103,8191,12241,49141,63487],67)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h315 : ¬Seed257Restricted.possible {37,61} s315 := by
  apply Seed257Restricted.cut {37,61} 13 0x3a0ca221ca78c38388c868d8ca0380e63283823880e223220fe0c298a028838cc282888c82888828880 _ [] (by decide +kernel)
  simp

def s316 : S := (210944,[103,8191,12241,49141,63487,149503],78)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h316 : ¬Seed257Restricted.possible {37,61} s316 := by
  apply Seed257Restricted.cut {37,61} 14 0x28a26a0cf0e30c0e9838de028d29a0a34b283831a43d9a6370e2870a224e038cf80ce0e0e02888288880 _ [] (by decide +kernel)
  simp

def s317 : S := (962432,[73,103,8191,49141,63487,131071,391711,524287],108)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h317 : ¬Seed257Restricted.possible {37,61} s317 := by
  apply Seed257Restricted.cut {37,61} 15 0x3e60e6280ca32879cfa4e0e31a4380298a63698380a2738738cc039938ca08dc0a2287369280 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
