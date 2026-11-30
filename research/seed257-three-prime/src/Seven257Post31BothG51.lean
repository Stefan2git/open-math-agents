import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s153 : S := (786432,[61,383,1663,8191,37591,131071,524287,786431],105)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h153 : ¬Seed257Restricted.possible {37,61} s153 := by
  apply Seed257Restricted.cut {37,61} 14 0x29e08e260a226280a230e377383a13e60a4ce038ce1e4a0f0a2038ca20288a0a00e238ca00b820 _ [] (by decide +kernel)
  simp

def s154 : S := (4194272,[3,383,37591,499711,1048573,2096893,3405823,4194271],125)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h154 : ¬Seed257Restricted.possible {37,61} s154 := by
  apply Seed257Restricted.cut {37,61} 17 0x29cf28e81e33238398a0e33eb00aa800aa802ac0007ab04a8122880e00 _ [] (by decide +kernel)
  simp

def s155 : S := (2096894,[3,383,1663,37591,131071,499711,1048573,2096893],109)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h155 : ¬Seed257Restricted.possible {37,61} s155 := by
  apply Seed257Restricted.cut {37,61} 15 0xe68837e60fce0393330a2230e039b00e63e0e4e780f8828880e30a6233838288c380289b03a0a00 _ [s154] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h154

end Seven257Post31Both
