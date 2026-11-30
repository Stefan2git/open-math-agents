import Seven257Restricted
import Seven257Post31Only61G82
import Seven257Post31Only61G83
import Seven257Post31Only61G85
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s288 : S := (488,[3,13,61,47,127,151],27)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h288 : ¬Seed257Restricted.possible {37,61} s288 := by
  apply Seed257Restricted.cut {37,61} 24 0x298a6898289a4e0a209ce0e21a34a0a200e38280a28282803888a220000 _ [s256,s247,s248,s250,s251,s255] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h256,h247,h248,h250,h251,h255⟩

def s289 : S := (524222,[13,61,47,127,28927,131071,524221],69)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h289 : ¬Seed257Restricted.possible {37,61} s289 := by
  apply Seed257Restricted.cut {37,61} 19 0x2e0b82880a6298c2e0f8282880288a0e38c038ce38c0a2a000ccce0a1ca0e269838dca038cf2828800a8a00 _ [] (by decide +kernel)
  simp

def s290 : S := (499712,[13,47,127,28927,131071,262111,499711],81)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h290 : ¬Seed257Restricted.possible {37,61} s290 := by
  apply Seed257Restricted.cut {37,61} 17 0x39fe0e31f8da2828843a40e280a628a02c28a0a00a80b283830a632800e28e00e3728398ca32802a00 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
