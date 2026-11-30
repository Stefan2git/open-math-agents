import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s72 : S := (1048574,[127,191,751,1663,8191,19423,131071,499711,1048573],114)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h72 : ¬Seed257Restricted.possible {37,61} s72 := by
  apply Seed257Restricted.cut {37,61} 12 0x3a7a600b8398a038e0f038ce0e200ce3236380a62869a1329838a21ccc29888a201f98828898298ca2310 _ [] (by decide +kernel)
  simp

def s73 : S := (4194272,[127,191,751,1663,19423,499711,524287,2096893,4194271],126)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h73 : ¬Seed257Restricted.possible {37,61} s73 := by
  apply Seed257Restricted.cut {37,61} 13 0x29e9398a038c32d80a80e336298a03b22838e0028a800b328a80a800ea0c2c1 _ [] (by decide +kernel)
  simp

def s74 : S := (2096894,[127,191,751,1663,19423,131071,499711,524287,2096893],121)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h74 : ¬Seed257Restricted.possible {37,61} s74 := by
  apply Seed257Restricted.cut {37,61} 14 0xf8ce1a5a698a029038fcc292986d0a803a2828039a27833838383884a8823b20a0284f00 _ [s73] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h73

end Seven257Post31Only61
