import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s15 : S := (33554168,[73,1663,16381,24481,524287,1572511,2013457,4194271],124)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h15 : ¬Seed257Restricted.possible {37,61} s15 := by
  apply Seed257Restricted.cut {37,61} 11 0x39f9393870f98c298c38ce07929b0a8079e33828870f328c1f840 _ [] (by decide +kernel)
  simp

def s16 : S := (2013458,[73,127,1663,7927,16381,24481,131071,524287,1572511],118)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h16 : ¬Seed257Restricted.possible {37,61} s16 := by
  apply Seed257Restricted.cut {37,61} 12 0x3e70a27c2c0a7380e83c28a0b028ce00e2838a00a2692828a0a028a028ca30f01e84e383387288f0a80a00 _ [] (by decide +kernel)
  simp

def s17 : S := (1689608,[73,127,1663,7927,16381,24481,131071,524287,1572511],118)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h17 : ¬Seed257Restricted.possible {37,61} s17 := by
  apply Seed257Restricted.cut {37,61} 16 0x38a1f9239cce328a0a028a304388a7338e30ea1c28a028ca00a6283ca0a30100e283828c28c388ce2040 _ [s16,s15] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h16,h15⟩

end Seven257Post31Only37
