import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s375 : S := (253952,[31,6121,8191,9343,79087,131071],73)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h375 : ¬Seed257Restricted.possible {37,61} s375 := by
  apply Seed257Restricted.cut {37,61} 13 0x2e0fa33280ce0e03c9e00e38638a0e20ca723903ca8380a2320a2029cf30e20e0a2338288380a00 _ [] (by decide +kernel)
  simp

def s376 : S := (131072,[31,6121,8191,9343,79087,131071],73)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h376 : ¬Seed257Restricted.possible {37,61} s376 := by
  apply Seed257Restricted.cut {37,61} 13 0xe32c39298e280a632e30e030a20e0e37933a24e0a0c38c88c300 _ [s375] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h375

def s377 : S := (9344,[31,4943,6121,8191,9343],52)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h377 : ¬Seed257Restricted.possible {37,61} s377 := by
  apply Seed257Restricted.cut {37,61} 14 0xa7a48c28c8a20c288e29830e2826398338880a22230f38832288838302888a0ccc0 _ [s376] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h376

end Seven257Post31Only37
