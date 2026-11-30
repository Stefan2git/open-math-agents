import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s204 : S := (33554168,[127,1663,499711,524287,1048447,6152191,7419583,33554167],142)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h204 : ¬Seed257Restricted.possible {37,61} s204 := by
  apply Seed257Restricted.cut {37,61} 17 0x39f9c2ec0a8132a0da5cf29e0388cf838c38c38e328388ce038e3000a8a8c0138ca18300 _ [] (by decide +kernel)
  simp

def s205 : S := (4194272,[127,751,1663,115931,499711,524287,1048447,4194271],120)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h205 : ¬Seed257Restricted.possible {37,61} s205 := by
  apply Seed257Restricted.cut {37,61} 18 0xe7e0e203e0a38cb8802a802b0b07829a7838ce38c38ca000ca0c0a72888388c0388cd0e98e0a02938980 _ [s204] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h204

def s206 : S := (2096894,[127,751,1663,115931,131071,499711,524287,1048447],115)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h206 : ¬Seed257Restricted.possible {37,61} s206 := by
  apply Seed257Restricted.cut {37,61} 13 0xe89c2c796ca0a31292338cca0a20a372828382880a1a33703e0e0e0e220e221dce60a300 _ [s205] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h205

end Seven257Post31Only61
