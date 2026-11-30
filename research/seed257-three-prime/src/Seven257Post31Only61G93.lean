import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s279 : S := (810368,[3,47,127,4831,8191,524287,810367],74)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h279 : ¬Seed257Restricted.possible {37,61} s279 := by
  apply Seed257Restricted.cut {37,61} 12 0x2aa40e89ccc3caa00290a82886a80a4a429a0e69283800a3738e028a00 _ [] (by decide +kernel)
  simp

def s280 : S := (786432,[3,13,127,487,4831,8191,524287,770047],81)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h280 : ¬Seed257Restricted.possible {37,61} s280 := by
  apply Seed257Restricted.cut {37,61} 12 0x3a8288688a1ae040a269ac43e0a00e9a0292a0a9c2ea000a7e03aa000a28a02a00a86900 _ [] (by decide +kernel)
  simp

def s281 : S := (770048,[3,13,47,127,487,4831,8191,524287],67)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h281 : ¬Seed257Restricted.possible {37,61} s281 := by
  apply Seed257Restricted.cut {37,61} 13 0xea028e28383803f80e3b0e0e380a2800e82c2888a23828298a228a0038ea002a80aa00000 _ [s279] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h279

end Seven257Post31Only61
