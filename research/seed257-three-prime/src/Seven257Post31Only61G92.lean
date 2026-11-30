import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s276 : S := (18048,[3,13,47,127,4831,15583],40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h276 : ¬Seed257Restricted.possible {37,61} s276 := by
  apply Seed257Restricted.cut {37,61} 16 0x3cca224e24a0a20a1e888c388ca63698c8298c0e20389228788a2029ea000 _ [] (by decide +kernel)
  simp

def s277 : S := (50648,[3,13,47,127,487,9661],36)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h277 : ¬Seed257Restricted.possible {37,61} s277 := by
  apply Seed257Restricted.cut {37,61} 13 0x28a633a00a818a783282a2280a1283e8320cde28224a26a092a2820aab20000a28ac000 _ [] (by decide +kernel)
  simp

def s278 : S := (9662,[3,13,47,127,487,9661],36)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h278 : ¬Seed257Restricted.possible {37,61} s278 := by
  apply Seed257Restricted.cut {37,61} 12 0xfda70e02a2803a782e0a68dc00a88a0a00b8e2a0a800a28e82800a82a0000 _ [s277] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h277

end Seven257Post31Only61
