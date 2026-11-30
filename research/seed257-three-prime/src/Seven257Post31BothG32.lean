import Seven257Restricted
import Seven257Post31BothG31
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s96 : S := (29874,[3,13,37,127,383,8191,15607],49)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h96 : ¬Seed257Restricted.possible {37,61} s96 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e08e20a22280a028a13a60ee030f29f30c2ca30ce22038888c0e3220b2380289e36a82a0000 _ [s94,s95] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h94,h95⟩

def s97 : S := (499424,[127,383,8191,92347,131071,499423],77)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h97 : ¬Seed257Restricted.possible {37,61} s97 := by
  apply Seed257Restricted.cut {37,61} 11 0x3da689ca64a70e2800a8298cce0e302c0a22887839ca0e0380 _ [] (by decide +kernel)
  simp

def s98 : S := (98048,[127,383,8191,15607,92347],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h98 : ¬Seed257Restricted.possible {37,61} s98 := by
  apply Seed257Restricted.cut {37,61} 18 0xfe9e4a288d380a0a2039a602898e320ce0e00f838380e200af02e30a208e220298ca08a20a220a00 _ [s97] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h97

end Seven257Post31Both
