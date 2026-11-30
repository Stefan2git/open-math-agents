import Seven257Restricted
import Seven257Post31Only37G2
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s9 : S := (524288,[37,823,1531,126943,131071,388111],74)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h9 : ¬Seed257Restricted.possible {37,61} s9 := by
  apply Seed257Restricted.cut {37,61} 17 0x29e3a0c0f28ce1a60b80288d0ca60a3338387733982320a0a0a222220 _ [] (by decide +kernel)
  simp

def s10 : S := (131072,[37,127,191,823,1531,126943,131071],70)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h10 : ¬Seed257Restricted.possible {37,61} s10 := by
  apply Seed257Restricted.cut {37,61} 16 0xa89299a438dca1e220a0a1ce1a26368e20e270398e22630ce000288888a20a0a2080 _ [s9,s7,s8] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h9,h7,h8⟩

def s11 : S := (48992,[37,127,191,823,1531,3967],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h11 : ¬Seed257Restricted.possible {37,61} s11 := by
  apply Seed257Restricted.cut {37,61} 19 0xa2a07a68280e60a3202b0ff03290c888e0e3088c29a9288d2320e0e2220e3c2c0e2222233cc0a0ce0a04 _ [s10] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h10

end Seven257Post31Only37
