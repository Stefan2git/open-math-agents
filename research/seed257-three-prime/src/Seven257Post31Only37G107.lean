import Seven257Restricted
import Seven257Post31Only37G105
import Seven257Post31Only37G106
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s321 : S := (524288,[73,103,8191,49141,63487,131071,391711,524287],108)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h321 : ¬Seed257Restricted.possible {37,61} s321 := by
  apply Seed257Restricted.cut {37,61} 15 0xf838de8333838800e9a602e0e92828c1e84a4a60e628079d039f98f638288337000 _ [s317,s320,s319] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h317,h320,h319⟩

def s322 : S := (391712,[73,103,8191,12241,49141,63487,131071],84)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h322 : ¬Seed257Restricted.possible {37,61} s322 := by
  apply Seed257Restricted.cut {37,61} 13 0x38f98893889c0a2286929839ca00a23633838c288e00e3282880e32838380e220 _ [] (by decide +kernel)
  simp

def s323 : S := (262112,[73,103,12241,49141,63487,131071,262111],89)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h323 : ¬Seed257Restricted.possible {37,61} s323 := by
  apply Seed257Restricted.cut {37,61} 12 0x3a60e630cf838c73a43e30e381e74e768890e29889c298a03800 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
