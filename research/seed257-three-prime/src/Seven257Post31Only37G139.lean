import Seven257Restricted
import Seven257Post31Only37G138
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s417 : S := (524288,[3,73,6121,16381,126943,131071,210943,524287],101)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h417 : ¬Seed257Restricted.possible {37,61} s417 := by
  apply Seed257Restricted.cut {37,61} 13 0x28f80f338381fdcca6128e20a24e70289e00e728c00a682c6892ca0a20e3028e028ca3280b01 _ [s416,s415] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h416,h415⟩

def s418 : S := (12535808,[3,103,16381,126943,131071,149503,12535807],93)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h418 : ¬Seed257Restricted.possible {37,61} s418 := by
  apply Seed257Restricted.cut {37,61} 12 0x389a0e82a0e20a0b53a628a0029a60b8ca129a4e6800aa00ac2800a2333838298ca230a2800 _ [] (by decide +kernel)
  simp

def s419 : S := (131072,[3,73,103,6121,16381,126943,131071],71)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h419 : ¬Seed257Restricted.possible {37,61} s419 := by
  apply Seed257Restricted.cut {37,61} 13 0xe79c8398a22280a28c00b98e0e312929a00e98299c28ca1ca60e0382998a60e0e3380a2238a00e000 _ [s414,s417,s418] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h414,h417,h418⟩

end Seven257Post31Only37
