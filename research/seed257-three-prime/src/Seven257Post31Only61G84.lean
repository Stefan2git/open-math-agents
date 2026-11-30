import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s252 : S := (4576064,[61,127,151,563,1663,524287,4194271],77)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h252 : ¬Seed257Restricted.possible {37,61} s252 := by
  apply Seed257Restricted.cut {37,61} 13 0x3a0e62298ca1a8392292802880e7838398cce02828ca0e0a2080e3382c8a038288e0a300 _ [] (by decide +kernel)
  simp

def s253 : S := (4194272,[61,127,151,563,524287,3405823,4194271],88)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h253 : ¬Seed257Restricted.possible {37,61} s253 := by
  apply Seed257Restricted.cut {37,61} 13 0x2a3f0a8e03e30029c28889fa039f3697280a2800e382828a0a000 _ [] (by decide +kernel)
  simp

def s254 : S := (1689608,[61,127,151,563,1663,131071,524287],72)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h254 : ¬Seed257Restricted.possible {37,61} s254 := by
  apply Seed257Restricted.cut {37,61} 15 0x3e33830e8e4382889e633380a280f30c288e0a002899b280a6288282882c02888a0a2228838288a001 _ [s252,s253] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h252,h253⟩

end Seven257Post31Only61
