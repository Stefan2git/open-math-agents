import Seven257Restricted
import Seven257Post31Only61G39
import Seven257Post31Only61G79
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s240 : S := (4832,[13,61,751,1523,4831],38)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h240 : ¬Seed257Restricted.possible {37,61} s240 := by
  apply Seed257Restricted.cut {37,61} 20 0xa62272838e1a4a6069e2a08799a78e20f0a20f82c380e233880e284a2820790e23284289b429800 _ [s239] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h239

def s241 : S := (752,[3,13,61,47,127,151],27)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h241 : ¬Seed257Restricted.possible {37,61} s241 := by
  apply Seed257Restricted.cut {37,61} 17 0xedcbc2c7a0c2803a630e08e23202a0a13e3028a02886e6ddbe08e3a0000e4e60e30a0da240 _ [s117] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h117

def s242 : S := (499712,[13,127,8191,9661,144103,499711],69)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h242 : ¬Seed257Restricted.possible {37,61} s242 := by
  apply Seed257Restricted.cut {37,61} 19 0x3a69e36890a4f8a1ca82298a639c3880a680a240a8038a780ca62a180a1a40ce00b80 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
