import Seven257Restricted
import Seven257Post31Only37G42
import Seven257Post31Only37G43
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s132 : S := (7592,[13,73,127,3967,4583],37)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h132 : ¬Seed257Restricted.possible {37,61} s132 := by
  apply Seed257Restricted.cut {37,61} 15 0x29a608a4b8228830a223330e30e3280a283840e80e223828c72a0a0280 _ [s128,s131] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h128,h131⟩

def s133 : S := (4584,[13,73,127,3967,4583],37)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h133 : ¬Seed257Restricted.possible {37,61} s133 := by
  apply Seed257Restricted.cut {37,61} 16 0xe3283869a08a8288332f8c0a280a2821f880e230e22282800a2283480 _ [s132] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h132

def s134 : S := (3968,[3,13,31,73,127,191],27)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h134 : ¬Seed257Restricted.possible {37,61} s134 := by
  apply Seed257Restricted.cut {37,61} 16 0x2888e22880a888e2639c3388288828288c28388a220a00a288e8a02000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
