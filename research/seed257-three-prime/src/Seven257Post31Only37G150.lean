import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s450 : S := (4194272,[3,73,383,8191,1048573,1685503,2031103,4194271],109)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h450 : ¬Seed257Restricted.possible {37,61} s450 := by
  apply Seed257Restricted.cut {37,61} 12 0x2cf382880a64e983998a00fa02a20d39e7880a8ce12980a6699838a00f838c388a038c0e32328e22830b8000 _ [] (by decide +kernel)
  simp

def s451 : S := (1685504,[3,73,3967,8191,131071,1048573,1568767,1685503],107)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h451 : ¬Seed257Restricted.possible {37,61} s451 := by
  apply Seed257Restricted.cut {37,61} 16 0x3e80e38830e34ca1e8e20a4e3880ab2813da0298e1e8a280a802a304f0a82c028ca0a22880029a6800 _ [] (by decide +kernel)
  simp

def s452 : S := (1568768,[3,73,823,3967,8191,131071,1048573,1568767],96)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h452 : ¬Seed257Restricted.possible {37,61} s452 := by
  apply Seed257Restricted.cut {37,61} 14 0xa678e4e730ce289238ce138a1a58cca282868900a6a00288e82800 _ [s451] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h451

end Seven257Post31Only37
