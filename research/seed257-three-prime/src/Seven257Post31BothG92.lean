import Seven257Restricted
import Seven257Post31BothG91
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s276 : S := (2096894,[3,61,131071,524287,786271,974431,1048447],99)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h276 : ¬Seed257Restricted.possible {37,61} s276 := by
  apply Seed257Restricted.cut {37,61} 15 0x289e70cc8a26998a0a138a64a6238c393ca20a20a6298a000a6290a20a92830e4388c0 _ [] (by decide +kernel)
  simp

def s277 : S := (1048448,[3,61,8191,131071,524287,786271,974431],92)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h277 : ¬Seed257Restricted.possible {37,61} s277 := by
  apply Seed257Restricted.cut {37,61} 12 0xa7a029b829cc6f0a731a0028a20f4e2a00289a4a2730e10 _ [s275] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h275

def s278 : S := (974432,[37,61,823,8191,131071,524287,786271,786431],105)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h278 : ¬Seed257Restricted.possible {37,61} s278 := by
  apply Seed257Restricted.cut {37,61} 13 0x38a21a60fc39dca1ce0c0e38e0698289a4a63287a0a0a216a130e2028889e40 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
