import Seven257Restricted
import Seven257Post31BothG94
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s285 : S := (1685504,[3,37,24571,131071,499711,524287,1048447,1685503],113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h285 : ¬Seed257Restricted.possible {37,61} s285 := by
  apply Seed257Restricted.cut {37,61} 12 0x3ca67e00b92288938a20a0a21ce37828828838c86938e000 _ [] (by decide +kernel)
  simp

def s286 : S := (974432,[3,37,823,8191,24571,131071,499711,524287],95)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h286 : ¬Seed257Restricted.possible {37,61} s286 := by
  apply Seed257Restricted.cut {37,61} 16 0x28e08e0a388e029a483328289a202a02aa800aa0000f838ca61e802a0cde9a0029e80a80aac02a8012e0b00 _ [s284,s285] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h284,h285⟩

def s287 : S := (524288,[3,37,823,8191,24571,131071,499711],76)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h287 : ¬Seed257Restricted.possible {37,61} s287 := by
  apply Seed257Restricted.cut {37,61} 16 0xa633333883e9c0a8c28938832828888828a0a0e18f82230e3236890a4a24a3830c00 _ [s282] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h282

end Seven257Post31Both
