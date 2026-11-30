import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s453 : S := (2031104,[3,73,383,823,131071,524287,1048447,2031103],99)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h453 : ¬Seed257Restricted.possible {37,61} s453 := by
  apply Seed257Restricted.cut {37,61} 15 0x289f99e42a880a4b2ca03a20a230b83338038ce0ce20e220a23338388288cca2003a0a8000e288a3a0a000 _ [] (by decide +kernel)
  simp

def s454 : S := (10113018,[3,73,383,3967,524287,1685503,2096893,4194271],107)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h454 : ¬Seed257Restricted.possible {37,61} s454 := by
  apply Seed257Restricted.cut {37,61} 10 0x3a780e338c0f280a2828280a23383288a0e2880a280b20388b2200 _ [] (by decide +kernel)
  simp

def s455 : S := (4194272,[3,73,383,3967,524287,1685503,2096893,4194271],107)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h455 : ¬Seed257Restricted.possible {37,61} s455 := by
  apply Seed257Restricted.cut {37,61} 13 0xe6298f8f829293a00fa0a0038cca82003e3e800e6838e4a48a0288a200e782883e4a48a0a2038ce303ca000 _ [s454] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h454

end Seven257Post31Only37
