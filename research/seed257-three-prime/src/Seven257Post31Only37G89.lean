import Seven257Restricted
import Seven257Post31Only37G88
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s267 : S := (388112,[13,73,127,191,1487,8191,131071],61)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h267 : ¬Seed257Restricted.possible {37,61} s267 := by
  apply Seed257Restricted.cut {37,61} 12 0x288e308a8218e7328a28800e868e1f9a46a281000e972898e6892869a03922a098e30c00 _ [s266,s265] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h266,h265⟩

def s268 : S := (131072,[13,73,127,191,1487,8191],44)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h268 : ¬Seed257Restricted.possible {37,61} s268 := by
  apply Seed257Restricted.cut {37,61} 14 0x2a230a2887a7a34ca6a804e02e4a002a20a8800b39a082a209299a690a0f820e38a20283cc0b2228800 _ [] (by decide +kernel)
  simp

def s269 : S := (8192,[13,73,127,191,1487,8191],44)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h269 : ¬Seed257Restricted.possible {37,61} s269 := by
  apply Seed257Restricted.cut {37,61} 14 0x3a693b7690a6d8a0298038a4ce0ce6238ce082a0138ce81a840a728a000 _ [s268,s267] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h268,h267⟩

end Seven257Post31Only37
