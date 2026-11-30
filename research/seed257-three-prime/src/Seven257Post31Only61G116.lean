import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s348 : S := (2096894,[19,103,751,3061,131071,1048573,1994623,2096893],107)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h348 : ¬Seed257Restricted.possible {37,61} s348 := by
  apply Seed257Restricted.cut {37,61} 12 0x3e8a00fc38f038a328c0e800a278a0f1e30f00e38dcc3983e0ca4a60a630e30298cca62828288c28806a10 _ [] (by decide +kernel)
  simp

def s349 : S := (1001984,[751,3061,8191,15583,131071,524287,1001983],100)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h349 : ¬Seed257Restricted.possible {37,61} s349 := by
  apply Seed257Restricted.cut {37,61} 12 0x288cde30a72939a0e0388cc7e64ce630a24389ce0e139ce0a1e40a6282869280 _ [] (by decide +kernel)
  simp

def s350 : S := (465272,[19,103,751,3061,8191,15583,131071],72)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h350 : ¬Seed257Restricted.possible {37,61} s350 := by
  apply Seed257Restricted.cut {37,61} 14 0x389ce384f9cc29390a38e20c329828a2078d3980e28c783880e87829cc38c0a23282880a2282800a228880 _ [s348,s349] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h348,h349⟩

end Seven257Post31Only61
