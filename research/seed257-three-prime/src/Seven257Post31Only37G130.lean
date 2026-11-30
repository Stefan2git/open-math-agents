import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s390 : S := (1572512,[103,3061,3967,49141,131071,149503,524221,524287],114)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h390 : ¬Seed257Restricted.possible {37,61} s390 := by
  apply Seed257Restricted.cut {37,61} 12 0x3e0f8ccf803fa02a00fe0b03a3002a30a80a28128ce0a20c0e323380 _ [] (by decide +kernel)
  simp

def s391 : S := (210944,[103,3061,3967,8191,49141,131071,149503],89)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h391 : ¬Seed257Restricted.possible {37,61} s391 := by
  apply Seed257Restricted.cut {37,61} 16 0xb88c3398e38a2003e993e00e6838e30ce6380f800a328a0a028a82801e40a34e632838c38c20e224 _ [s390] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h390

def s392 : S := (149504,[103,3061,3967,8191,49141,131071,149503],89)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h392 : ¬Seed257Restricted.possible {37,61} s392 := by
  apply Seed257Restricted.cut {37,61} 15 0xe79e3283873f0fa03ce0293884f8c388c32886900f638e34e70ce1c298a00e3210 _ [s391] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h391

end Seven257Post31Only37
