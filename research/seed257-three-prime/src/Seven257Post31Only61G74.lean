import Seven257Restricted
import Seven257Post31Only61G73
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s222 : S := (499712,[61,127,1663,4831,8191,9011,131071],75)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h222 : ¬Seed257Restricted.possible {37,61} s222 := by
  apply Seed257Restricted.cut {37,61} 15 0x3e3388280b2f0e9cc0f283c0e928cc38ce8028b0038a20a228800e382838e0a00a28280e28828280e0 _ [] (by decide +kernel)
  simp

def s223 : S := (524222,[61,127,1663,4831,9011,131071,262111],80)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h223 : ¬Seed257Restricted.possible {37,61} s223 := by
  apply Seed257Restricted.cut {37,61} 12 0x298cf80e328880e286ca234a038e30a80a8280e33828a00e280f38b02a000e8ce20a038e0a22880290 _ [] (by decide +kernel)
  simp

def s224 : S := (262112,[61,127,1663,4831,8191,9011,131071],75)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h224 : ¬Seed257Restricted.possible {37,61} s224 := by
  apply Seed257Restricted.cut {37,61} 19 0x3ec2cc7f0f31f2828870388e1329838d8ff80c830fe202988cc0e90298a200a63880a2038e08c0 _ [s222,s221] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h222,h221⟩

end Seven257Post31Only61
