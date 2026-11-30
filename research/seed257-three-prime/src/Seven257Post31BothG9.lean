import Seven257Restricted
import Seven257Post31BothG4
import Seven257Post31BothG7
import Seven257Post31BothG8
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s27 : S := (3848,[13,37,127,487,1151],31)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h27 : ¬Seed257Restricted.possible {37,61} s27 := by
  apply Seed257Restricted.cut {37,61} 17 0xa23a789a4e29c2a0200f28a4a2698338202a10239838c0e3288288a0280 _ [s26] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h26

def s28 : S := (1152,[3,3,13,37,127,487],24)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h28 : ¬Seed257Restricted.possible {37,61} s28 := by
  apply Seed257Restricted.cut {37,61} 17 0x2898f8e0a0de0c0cce0e0a1a222282288c8a0a20a280a02a82013a2628e0a828a0000 _ [s13,s22] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h13,h22⟩

def s29 : S := (46752,[3,13,127,487,887,8191],40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h29 : ¬Seed257Restricted.possible {37,61} s29 := by
  apply Seed257Restricted.cut {37,61} 13 0x2e33f82880a230388884a68a029b380c388cc930a2232230e60e3228822a2c8a202802a8802cc2882a0a00 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
