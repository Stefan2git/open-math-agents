import Seven257Restricted
import Seven257Post31BothG84
import Seven257Post31BothG85
import Seven257Post31BothG98
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s297 : S := (8192,[3,37,61,823,6143,8191],44)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h297 : ¬Seed257Restricted.possible {37,61} s297 := by
  apply Seed257Restricted.cut {37,61} 19 0x3a2238e222328823882a338c80a80ac2002aa82000aa80c100 _ [s256,s255,s295,s296] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h256,h255,h295,h296⟩

def s298 : S := (6144,[3,3,37,61,823],20)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h298 : ¬Seed257Restricted.possible {37,61} s298 := by
  apply Seed257Restricted.cut {37,61} 12 0xa22762a4a20a36982880e2329c2880a222880a228a82a800a8002a00 _ [s253] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h253

def s299 : S := (473952,[3,37,61,4937,8191,131071],51)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h299 : ¬Seed257Restricted.possible {37,61} s299 := by
  apply Seed257Restricted.cut {37,61} 15 0x3e838839384fe0e2803d2928832870fa20a228828038898e802a0a80a2813ca0380e0e6332ca08280 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
