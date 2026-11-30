import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s162 : S := (524222,[3,151,751,15607,26407,131071,262111],78)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h162 : ¬Seed257Restricted.possible {37,61} s162 := by
  apply Seed257Restricted.cut {37,61} 16 0x39e81a68da360288a2288812e0a7228381a84e428908e37283834e82887f812d38393387389cf2800ac0 _ [] (by decide +kernel)
  simp

def s163 : S := (524288,[3,151,751,26407,131071,262111,499423,524287],102)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h163 : ¬Seed257Restricted.possible {37,61} s163 := by
  apply Seed257Restricted.cut {37,61} 12 0x3cb30f18e0f38380e928e280298ca0a128983898c2880e267983888ce20a281a380f01 _ [] (by decide +kernel)
  simp

def s164 : S := (499424,[3,151,751,26407,131071,262111,499423],83)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h164 : ¬Seed257Restricted.possible {37,61} s164 := by
  apply Seed257Restricted.cut {37,61} 17 0xa39838ca0a18a0c38a1a0c7e0e1f8c3398c330e3308a0e0dfa000 _ [s163] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h163

end Seven257Post31Only61
