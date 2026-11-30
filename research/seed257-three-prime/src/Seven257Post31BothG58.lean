import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s174 : S := (14434944,[383,1663,131071,262111,1048573,7995391,14434943],117)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h174 : ¬Seed257Restricted.possible {37,61} s174 := by
  apply Seed257Restricted.cut {37,61} 12 0x39fe23870288e320e4e0a200a62222288884a232833882328888691 _ [] (by decide +kernel)
  simp

def s175 : S := (6291438,[61,383,1663,37591,131071,262111,6291437],94)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h175 : ¬Seed257Restricted.possible {37,61} s175 := by
  apply Seed257Restricted.cut {37,61} 12 0x3b98298a06a10e78a1c3a4a26378cb10a38a079e08ca22438dca2003ce0e20e381a4a70a233800 _ [] (by decide +kernel)
  simp

def s176 : S := (163053824,[3,61,262111,1048573,4811647,67108351,163053823],117)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h176 : ¬Seed257Restricted.possible {37,61} s176 := by
  apply Seed257Restricted.cut {37,61} 10 0x29e0a230a82a80a42a18a602a0a20a2280f838c288a038a0e0028ca0e0e38a228001 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
