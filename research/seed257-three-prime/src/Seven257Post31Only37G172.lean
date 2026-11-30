import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s516 : S := (131072,[13,37,47,191,991,16381,131071],59)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h516 : ¬Seed257Restricted.possible {37,61} s516 := by
  apply Seed257Restricted.cut {37,61} 13 0x28a1e89c0a298a1828a630a2280e8da388a202a0029a70eb0a6c4b000b828e29c3a280000 _ [] (by decide +kernel)
  simp

def s517 : S := (7928,[13,37,47,191,991],28)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h517 : ¬Seed257Restricted.possible {37,61} s517 := by
  apply Seed257Restricted.cut {37,61} 14 0xb838a2ce200a83cb0ace02888a028802e00388898e683880a81eaca00a800388a228830cb800a2728280 _ [s516] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h516

def s518 : S := (192,[13,31,37,47,191],23)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h518 : ¬Seed257Restricted.possible {37,61} s518 := by
  apply Seed257Restricted.cut {37,61} 15 0xa239ca800a6288a4a6e0a00a262930a674a608a20a02a3800 _ [s517] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h517

end Seven257Post31Only37
