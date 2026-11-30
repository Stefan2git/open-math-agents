import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s171 : S := (149504,[3,31,73,127,191,1663,16381],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h171 : ¬Seed257Restricted.possible {37,61} s171 := by
  apply Seed257Restricted.cut {37,61} 14 0x388e233822880e88a202a03a220ca220e230a3288328c828c8a200a22a0a0b20b228800e82a00f2e02a8000 _ [] (by decide +kernel)
  simp

def s172 : S := (786432,[73,1663,16381,131071,388111,507901,524287,786431],120)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h172 : ¬Seed257Restricted.possible {37,61} s172 := by
  apply Seed257Restricted.cut {37,61} 14 0x3a6980a79e00ac4e7398cccce1398cca8139cdca7039e78a1c38c38a0a0700e63388e02c4 _ [] (by decide +kernel)
  simp

def s173 : S := (326959098,[73,507901,776221,1048573,33548287,33554167,326959097],139)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h173 : ¬Seed257Restricted.possible {37,61} s173 := by
  apply Seed257Restricted.cut {37,61} 11 0x38dce383339ca728288c38ce0038e1ca738288c38ce00e383a004a6339c0 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
