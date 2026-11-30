import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s414 : S := (240608,[3,6121,16381,126943,131071,240607],76)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h414 : ¬Seed257Restricted.possible {37,61} s414 := by
  apply Seed257Restricted.cut {37,61} 14 0x3998a1a230ea82880f838c388138cce1a4388ca0e2338380a6398c38d0e6280e20e3330298e7380e4ce00 _ [] (by decide +kernel)
  simp

def s415 : S := (16777184,[3,73,16381,131071,210943,524287,12535807,16248703],119)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h415 : ¬Seed257Restricted.possible {37,61} s415 := by
  apply Seed257Restricted.cut {37,61} 14 0x2ce828f28a2000f386e3384fcce138e30f0e8281b2828c400a4a4a62c73380 _ [] (by decide +kernel)
  simp

def s416 : S := (16248704,[3,73,16381,126943,131071,210943,524287,12535807],112)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h416 : ¬Seed257Restricted.possible {37,61} s416 := by
  apply Seed257Restricted.cut {37,61} 14 0x3e34a8839e26889e42e3000e68a10e628c0f8a70e0e3332884f0398a3038a20a2800a238a00 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
