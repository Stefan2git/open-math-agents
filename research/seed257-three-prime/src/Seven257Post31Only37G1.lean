import Seven257Restricted
import Seven257Post31Only37G0
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s3 : S := (992,[37,103,127,191,383,991],41)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h3 : ¬Seed257Restricted.possible {37,61} s3 := by
  apply Seed257Restricted.cut {37,61} 17 0x38ce08a20a08929de79a2433e70e6380db2898028a128ca180a3272c80a220e62828838304c _ [s1,s2] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h1,h2⟩

def s4 : S := (131072,[37,191,823,1531,8191,62983],58)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h4 : ¬Seed257Restricted.possible {37,61} s4 := by
  apply Seed257Restricted.cut {37,61} 13 0x38b93cce70a02ca4a00e22380e69e8839ca0a28003ca02e88830e2230f38280c388a2090 _ [] (by decide +kernel)
  simp

def s5 : S := (48992,[37,191,823,1531,7873,8191],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h5 : ¬Seed257Restricted.possible {37,61} s5 := by
  apply Seed257Restricted.cut {37,61} 12 0xe6373828838a4a20ce693328c83903a879a7380e8238a028a20b0003ce0a30e30a0a2220e4a2220e10 _ [s4] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h4

end Seven257Post31Only37
