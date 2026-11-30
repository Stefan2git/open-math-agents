import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s162 : S := (151887872,[3,191,1663,63487,1048573,2096893,67108351,151887871],126)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h162 : ¬Seed257Restricted.possible {37,61} s162 := by
  apply Seed257Restricted.cut {37,61} 14 0x3aa06ea000fa8f800fe03e8a2a0a800003ceaa0000a6cc3cf0a30698a31e3840 _ [] (by decide +kernel)
  simp

def s163 : S := (67108352,[3,191,1663,18541,63487,131071,1048573,2096893],104)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h163 : ¬Seed257Restricted.possible {37,61} s163 := by
  apply Seed257Restricted.cut {37,61} 12 0x28f2dc3c29ca038ce03a4a0a30a22806980f289a24e129a40beaa2000aa8000 _ [] (by decide +kernel)
  simp

def s164 : S := (54493184,[3,191,18541,63487,131071,1048573,2096893,54493183],119)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h164 : ¬Seed257Restricted.possible {37,61} s164 := by
  apply Seed257Restricted.cut {37,61} 11 0x298e4a63928cce800f82892e0a3384b7c28d3ce30a06ca0a8828138e1e384e8000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
