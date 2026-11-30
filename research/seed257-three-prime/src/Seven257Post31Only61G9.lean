import Seven257Restricted
import Seven257Post31Only61G8
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s27 : S := (131072,[13,127,751,12241,15583,19423],58)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h27 : ¬Seed257Restricted.possible {37,61} s27 := by
  apply Seed257Restricted.cut {37,61} 17 0x3a4a29a48a0e200a884f388e8898a18a602a00e2e30b00a882a200c0a9e80a602a08a2206888a20a10 _ [] (by decide +kernel)
  simp

def s28 : S := (15584,[13,127,607,751,12241,15583],53)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h28 : ¬Seed257Restricted.possible {37,61} s28 := by
  apply Seed257Restricted.cut {37,61} 17 0xe29b88028e7e8c3c0e24a2382810a94e3286228c03e3738823380ba6022a0a13e1a9700b2c400b929cd38d0 _ [s27,s25,s26] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h27,h25,h26⟩

def s29 : S := (131072,[127,751,6121,8191,19423,50647,131071],85)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h29 : ¬Seed257Restricted.possible {37,61} s29 := by
  apply Seed257Restricted.cut {37,61} 16 0x38cf29298708a24a783e6203a60a60e9fc2d38380a0c299ca1e70280e2388240 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
