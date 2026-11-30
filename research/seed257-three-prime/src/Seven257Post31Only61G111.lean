import Seven257Restricted
import Seven257Post31Only61G110
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s333 : S := (131072,[103,1531,1951,6007,16381,19423,131071],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h333 : ¬Seed257Restricted.possible {37,61} s333 := by
  apply Seed257Restricted.cut {37,61} 13 0x38e9cc38a203ca000e78b80a68039a0da7888d80388a10a24a867e0e0ca209389e24a222600 _ [s331,s332] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h331,h332⟩

def s334 : S := (155384,[103,1531,6007,8191,15607,155383],70)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h334 : ¬Seed257Restricted.possible {37,61} s334 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e8c880f39f0c298a38384e68a138e28a03e043890f8a2812c7892ce2080a83832888382288800 _ [] (by decide +kernel)
  simp

def s335 : S := (1048574,[103,1531,6007,19423,131071,499423,1048447,1048573],116)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h335 : ¬Seed257Restricted.possible {37,61} s335 := by
  apply Seed257Restricted.cut {37,61} 17 0x39ca26893838c739f83e0e37038dca0e210a4fcf330f33281e2284e71292dc0e328800a4e87280 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
