import Seven257Restricted
import Seven257Post31Only61G61
import Seven257Post31Only61G62
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s189 : S := (1048448,[61,127,151,1663,6007,6143,524287,1048447],91)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h189 : ¬Seed257Restricted.possible {37,61} s189 := by
  apply Seed257Restricted.cut {37,61} 17 0xe3e80ea0a802e06a0cb2281ba06a03fca803a67c30e0e62283682ca3c000000 _ [s188] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h188

def s190 : S := (6144,[61,127,151,1663,6007,6143],52)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h190 : ¬Seed257Restricted.possible {37,61} s190 := by
  apply Seed257Restricted.cut {37,61} 15 0xfa20383a303a384e3380e3280a0a2281f9298328c2a03ce0003e30a4e38280a638a0a00e00a638c80 _ [s183,s186,s189] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h183,h186,h189⟩

def s191 : S := (499712,[127,1663,9661,131071,262111,288383,499711],99)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h191 : ¬Seed257Restricted.possible {37,61} s191 := by
  apply Seed257Restricted.cut {37,61} 14 0x28cca32383e0a0b3038ca20e28a03a03a0a0078e218399cc0f828a0a1da0e0a2203c3898a2840e4e3933820 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
