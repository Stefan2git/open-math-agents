import Seven257Restricted
import Seven257Post31Only61G37
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s114 : S := (249728,[47,1663,1951,6091,8191,9661,131071],79)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h114 : ¬Seed257Restricted.possible {37,61} s114 := by
  apply Seed257Restricted.cut {37,61} 13 0x38a20a60a4e60e218a620f3878dce1c292288298a220a0a200ee00 _ [] (by decide +kernel)
  simp

def s115 : S := (262112,[47,1663,1951,8191,9661,131071,194911],84)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h115 : ¬Seed257Restricted.possible {37,61} s115 := by
  apply Seed257Restricted.cut {37,61} 11 0x389ca0a278e20ce00f898a02890e20e36983993e0e24e260e202898338ce0e0e0a0e20c0 _ [] (by decide +kernel)
  simp

def s116 : S := (131072,[47,1663,1951,6091,8191,9661,131071],79)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h116 : ¬Seed257Restricted.possible {37,61} s116 := by
  apply Seed257Restricted.cut {37,61} 20 0xa2362879a260ca22029a60a64a633878a0e1ce0e21e6000f833298ce6330e4a4cccc38c382388e20c00 _ [s114,s113,s115] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h114,h113,h115⟩

end Seven257Post31Only61
