import Seven257Restricted
import Seven257Post31Only37G100
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s303 : S := (2096894,[97927,131071,240607,253951,524287,1048447,1572511],125)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h303 : ¬Seed257Restricted.possible {37,61} s303 := by
  apply Seed257Restricted.cut {37,61} 14 0x2a0e31e3283383930a27e93800f3329cce30ce038ce038a0e0e0288ce04a7ca038c28ca0e0a0390e28231 _ [] (by decide +kernel)
  simp

def s304 : S := (1048448,[49141,97927,131071,240607,253951,524287,1048447],120)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h304 : ¬Seed257Restricted.possible {37,61} s304 := by
  apply Seed257Restricted.cut {37,61} 13 0x3998e20f83883887e0a24c0e33a60e300e3729828c38388281a222240 _ [s302,s303] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h302,h303⟩

def s305 : S := (262112,[8191,49141,97927,131071,240607,253951],94)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h305 : ¬Seed257Restricted.possible {37,61} s305 := by
  apply Seed257Restricted.cut {37,61} 16 0xb83c83928a0e0a218ce2389383288690a03e798a130a27a693800a23384e36920a221a224a02880 _ [s304] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h304

end Seven257Post31Only37
