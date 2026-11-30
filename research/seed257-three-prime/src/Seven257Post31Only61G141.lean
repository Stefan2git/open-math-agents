import Seven257Restricted
import Seven257Post31Only61G125
import Seven257Post31Only61G140
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s423 : S := (1952,[3,47,103,151,1951],28)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h423 : ¬Seed257Restricted.possible {37,61} s423 := by
  apply Seed257Restricted.cut {37,61} 15 0x28dbb00e2228e69ce20b0a7a402a00e22a0a00e88280a282800a6a200 _ [] (by decide +kernel)
  simp

def s424 : S := (1812,[61,47,103,1811],25)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h424 : ¬Seed257Restricted.possible {37,61} s424 := by
  apply Seed257Restricted.cut {37,61} 12 0x2a78282a20a3228800b2338c2a20a0a30323e62883c79280e62882888a20028cca6800 _ [] (by decide +kernel)
  simp

def s425 : S := (104,[3,19,61,47,103],20)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h425 : ¬Seed257Restricted.possible {37,61} s425 := by
  apply Seed257Restricted.cut {37,61} 18 0x3a20a8390a8389228822882860a389282880a100e8268a820a284a32038892888a1a260ce0a400 _ [s376,s375,s421,s422,s423,s424] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h376,h375,h421,h422,h423,h424⟩

end Seven257Post31Only61
