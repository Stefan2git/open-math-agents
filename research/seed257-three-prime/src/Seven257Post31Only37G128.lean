import Seven257Restricted
import Seven257Post31Only37G127
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s384 : S := (587712,[3,103,3061,7933,8191,9343,131071,524287],91)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h384 : ¬Seed257Restricted.possible {37,61} s384 := by
  apply Seed257Restricted.cut {37,61} 17 0xe269cc28c28c298398ce3299ca70b0a281e438a00a632880288b31a43e30f0a30a602a2c0bc0a82a00e000 _ [s381,s382,s383] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h381,h382,h383⟩

def s385 : S := (524288,[3,103,3061,7933,9343,131071,262111,524287],96)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h385 : ¬Seed257Restricted.possible {37,61} s385 := by
  apply Seed257Restricted.cut {37,61} 16 0x38df938980ea12ca7ccf3f8c4a6900a69b000a86a82800aa02a00a7c00 _ [] (by decide +kernel)
  simp

def s386 : S := (262112,[3,103,3061,7933,9343,131071,262111],77)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h386 : ¬Seed257Restricted.possible {37,61} s386 := by
  apply Seed257Restricted.cut {37,61} 13 0xa86a0a1a80289a37ce4e290f4b98c3288a1288e3281a84000 _ [s385] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h385

end Seven257Post31Only37
