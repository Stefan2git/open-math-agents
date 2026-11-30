import Seven257Restricted
import Seven257Post31Only61G11
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s36 : S := (12242,[13,127,487,607,751,8191,12241],61)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h36 : ¬Seed257Restricted.possible {37,61} s36 := by
  apply Seed257Restricted.cut {37,61} 14 0xa28da2288a482a038a82a0003e8a039888a30a88a02a02a80a8000e2293eae0a800a802a0000 _ [s35] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h35

def s37 : S := (15584,[13,127,487,607,3061,6007,8191],62)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h37 : ¬Seed257Restricted.possible {37,61} s37 := by
  apply Seed257Restricted.cut {37,61} 13 0x29a58ecd0b3392e203a18e87383824b8892880288e20a0a21290 _ [] (by decide +kernel)
  simp

def s38 : S := (6122,[13,127,487,607,6007,6121],50)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h38 : ¬Seed257Restricted.possible {37,61} s38 := by
  apply Seed257Restricted.cut {37,61} 17 0x29a70e8287a08e300a278e3800f6830a68a880e36329a0c2803a0289c38c0a281ca0f1 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
