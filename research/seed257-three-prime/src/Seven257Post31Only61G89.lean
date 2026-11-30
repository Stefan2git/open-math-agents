import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s267 : S := (524222,[13,47,127,151,487,24571,524221],62)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h267 : ¬Seed257Restricted.possible {37,61} s267 := by
  apply Seed257Restricted.cut {37,61} 12 0x289e23e0cca37038a383c0ce290e778b8f00a88ca80000a2a0e630f882a038a000 _ [] (by decide +kernel)
  simp

def s268 : S := (262112,[13,47,127,151,487,24571,262111],61)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h268 : ¬Seed257Restricted.possible {37,61} s268 := by
  apply Seed257Restricted.cut {37,61} 13 0xf83a0f9d83a0c0e8829a7202a32c0a802a34ce20a220a828002e33ca000 _ [s267] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h267

def s269 : S := (202592,[13,47,127,151,487,8191,24571],56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h269 : ¬Seed257Restricted.possible {37,61} s269 := by
  apply Seed257Restricted.cut {37,61} 12 0xaa438e9ce038c0f8a028838ca0a00e2228138e2332e20388b0388cca8cc0e22e2000a8e010 _ [s268] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h268

end Seven257Post31Only61
