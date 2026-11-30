import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s111 : S := (2096894,[3,127,383,61561,131071,249727,1048573,2096893],105)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h111 : ¬Seed257Restricted.possible {37,61} s111 := by
  apply Seed257Restricted.cut {37,61} 16 0x288e220e63838e9838c380e323880f281e70288d29e60e280e28381a24a00f0a228c0 _ [] (by decide +kernel)
  simp

def s112 : S := (1048574,[3,127,383,61561,131071,249727,1048447,1048573],104)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h112 : ¬Seed257Restricted.possible {37,61} s112 := by
  apply Seed257Restricted.cut {37,61} 14 0xe93a4b1ce6328398dcce0e22801a82898a1a53323e30a224ca828000 _ [s111] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h111

def s113 : S := (780288,[3,127,383,8191,61561,131071,249727,524287],96)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h113 : ¬Seed257Restricted.possible {37,61} s113 := by
  apply Seed257Restricted.cut {37,61} 14 0xfa9a00a9a02c03938338873898a6028d8ccca670e238828387a287038e803a280ac00298ce282a00a28a000 _ [s112] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h112

end Seven257Post31Both
