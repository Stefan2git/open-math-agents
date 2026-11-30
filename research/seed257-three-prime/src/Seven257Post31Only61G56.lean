import Seven257Restricted
import Seven257Post31Only61G53
import Seven257Post31Only61G54
import Seven257Post31Only61G55
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s168 : S := (131072,[3,151,751,8191,15607,26407,131071],73)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h168 : ¬Seed257Restricted.possible {37,61} s168 := by
  apply Seed257Restricted.cut {37,61} 18 0x39a2c69793e0a262838a0e03e00b84a0e4ca03920a333e230a86a1c38c3932838a1a0c4e32827b00000 _ [s165,s162,s164,s167] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h165,h162,h164,h167⟩

def s169 : S := (15608,[3,151,751,1951,3301,8191],50)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h169 : ¬Seed257Restricted.possible {37,61} s169 := by
  apply Seed257Restricted.cut {37,61} 14 0xa7a26828b800a2288a63368a0ac003a280028b22880b80ac2a004ca20 _ [s159] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h159

def s170 : S := (15608,[151,751,1951,3301,6143],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h170 : ¬Seed257Restricted.possible {37,61} s170 := by
  apply Seed257Restricted.cut {37,61} 19 0x389c8e88dc3938a1a4a080e3270e221a4e6282a4a248a0a21a438a033388838828288720 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
