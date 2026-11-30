import Seven257Restricted
import Seven257Post31Only61G9
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s30 : S := (50648,[127,751,6121,8191,19423,50647],68)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h30 : ¬Seed257Restricted.possible {37,61} s30 := by
  apply Seed257Restricted.cut {37,61} 13 0xe3e6380a226639dc38ca02ce0e0e00e3812f80a220f332838a2082890a82388328800 _ [s29] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h29

def s31 : S := (63128,[13,127,607,751,6121,8191,15583],65)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h31 : ¬Seed257Restricted.possible {37,61} s31 := by
  apply Seed257Restricted.cut {37,61} 13 0x3a680e38a079a20b1a279803839e60b0e0c0a2228822c880a32328a08c280a2231 _ [] (by decide +kernel)
  simp

def s32 : S := (15584,[13,127,487,607,751,6121,8191],60)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h32 : ¬Seed257Restricted.possible {37,61} s32 := by
  apply Seed257Restricted.cut {37,61} 14 0xa86c38a0928a1a60e0a8270e728284298c8e20ca2220f0e30a22813d0 _ [s30] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h30

end Seven257Post31Only61
