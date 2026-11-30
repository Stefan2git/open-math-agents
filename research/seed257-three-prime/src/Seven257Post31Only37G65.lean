import Seven257Restricted
import Seven257Post31Only37G64
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s195 : S := (4194272,[3,127,16381,223087,507901,524287,3405823,4194271],118)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h195 : ¬Seed257Restricted.possible {37,61} s195 := by
  apply Seed257Restricted.cut {37,61} 16 0x38a298388ce00e2398ce3299a66b1038e88f0038e2e262e80a00e88a82a0000aa83000e3828ca828000 _ [] (by decide +kernel)
  simp

def s196 : S := (1689608,[3,127,1663,16381,131071,223087,507901,524287],102)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h196 : ¬Seed257Restricted.possible {37,61} s196 := by
  apply Seed257Restricted.cut {37,61} 12 0xa6238cca292983880e33733288cc038dca0e1e4e0a28281e02cda2e042a20a24e3328828a800a2800 _ [s195] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h195

def s197 : S := (393144,[3,127,1663,16381,131071,223087,253951],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h197 : ¬Seed257Restricted.possible {37,61} s197 := by
  apply Seed257Restricted.cut {37,61} 12 0xe938e08ca63f30a8038a000a7da300e639a028a04e27d0e2838688388a213a280e88a20028a28002a00 _ [s193,s194,s196] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h193,h194,h196⟩

end Seven257Post31Only37
