import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s0 : S := (15392,[13,37,191,487,12241],35)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h0 : ¬Seed257Restricted.possible {37,61} s0 := by
  apply Seed257Restricted.cut {37,61} 13 0x38ca62a20b080e83a4c29392238390a6a0238382e0388a00 _ [] (by decide +kernel)
  simp

def s1 : S := (9932,[13,37,191,487,6121],34)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h1 : ¬Seed257Restricted.possible {37,61} s1 := by
  apply Seed257Restricted.cut {37,61} 15 0xaa2028e08a669e62287982888028cca2220e00e2840b288c929a4a6330a0e32182922280 _ [s0] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h0

def s2 : S := (16382,[13,37,191,487,6121,16381],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h2 : ¬Seed257Restricted.possible {37,61} s2 := by
  apply Seed257Restricted.cut {37,61} 13 0x39a238e282803b806929873e0a3280a4e38a02a000b8de0c2c88e32820e228883888a238c8000 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
