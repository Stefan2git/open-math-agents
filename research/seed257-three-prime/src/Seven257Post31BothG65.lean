import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s195 : S := (524288,[3,37,127,383,1663,31231,524221,524287],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h195 : ¬Seed257Restricted.possible {37,61} s195 := by
  apply Seed257Restricted.cut {37,61} 14 0x3a698298c383884a22369f830e234ea930e3029a22268f8286a800a38a8000a63a1fcf00a2ac00000 _ [] (by decide +kernel)
  simp

def s196 : S := (374772,[3,37,127,383,1663,31231,262111],62)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h196 : ¬Seed257Restricted.possible {37,61} s196 := by
  apply Seed257Restricted.cut {37,61} 12 0xa23e2082ce0f2ce0b002b0a683c2880f298ca03f0a683c2880f33a2c0a8000ee000 _ [s195] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h195

def s197 : S := (196584,[3,37,127,383,1663,8191,31231],57)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h197 : ¬Seed257Restricted.possible {37,61} s197 := by
  apply Seed257Restricted.cut {37,61} 12 0xb3a0c29e90a86a1c38de42e20e21f43a000e2228a0ccf328308e22288e20f388e20b00a8000 _ [s196] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h196

end Seven257Post31Both
