import Seven257Restricted
import Seven257Post31Only61G75
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s228 : S := (91622,[61,127,751,1663,4831,49141],57)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h228 : ¬Seed257Restricted.possible {37,61} s228 := by
  apply Seed257Restricted.cut {37,61} 18 0x2e0e2333884a4e38ca60a7c3338802298c3888ca0384e38c288a02883288828c8838c0e02891e23234a60e20 _ [s226,s227] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h226,h227⟩

def s229 : S := (1048574,[127,751,1663,4831,31231,131071,786271,1048573],107)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h229 : ¬Seed257Restricted.possible {37,61} s229 := by
  apply Seed257Restricted.cut {37,61} 13 0x28ce8e29e029ce780a280028f83f80a32800b3a30c3cfc0a28280a3c2a02cc00688e30e2880f82a0132980 _ [] (by decide +kernel)
  simp

def s230 : S := (31232,[61,127,751,1663,4831,24571],56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h230 : ¬Seed257Restricted.possible {37,61} s230 := by
  apply Seed257Restricted.cut {37,61} 15 0xa6e0a6328803e92888298e0a0a204398a284e903ca0a038699f0b38e0c0a30a383c30f322880a180e380 _ [s228] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h228

end Seven257Post31Only61
