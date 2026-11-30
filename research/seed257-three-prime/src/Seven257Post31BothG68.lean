import Seven257Restricted
import Seven257Post31BothG66
import Seven257Post31BothG67
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s204 : S := (2096894,[3,37,127,383,1663,31231,131071,2096893],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h204 : ¬Seed257Restricted.possible {37,61} s204 := by
  apply Seed257Restricted.cut {37,61} 16 0xa78b32a0cf3029c9e2a038e22b004e9e4b8a82800a3a202e8a0028a000000 _ [s203,s202,s201] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h203,h202,h201⟩

def s205 : S := (1048448,[3,37,127,383,1663,31231,131071,1048447],81)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h205 : ¬Seed257Restricted.possible {37,61} s205 := by
  apply Seed257Restricted.cut {37,61} 15 0x29ea0328a082688de328828c2887a0e0e28828384a89a88000a38ac0000 _ [s199,s204] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h199,h204⟩

def s206 : S := (749544,[3,37,127,383,1663,8191,31231,131071],74)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h206 : ¬Seed257Restricted.possible {37,61} s206 := by
  apply Seed257Restricted.cut {37,61} 18 0xa27a6980e0a2824bb138a6b10a37e10e803cb798faa8000b42d2898a8728c0289a2e2800000 _ [s205] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h205

end Seven257Post31Both
