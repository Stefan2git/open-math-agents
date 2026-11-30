import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s84 : S := (786432,[13,15607,75181,98047,131071,262111,524287,786431],120)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h84 : ¬Seed257Restricted.possible {37,61} s84 := by
  apply Seed257Restricted.cut {37,61} 12 0x2ca0a21fa200e628ce1a34f838380e6338c388c03e0288e28280b028c4 _ [] (by decide +kernel)
  simp

def s85 : S := (4194272,[3,13,15607,75181,98047,524221,524287,4194271],108)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h85 : ¬Seed257Restricted.possible {37,61} s85 := by
  apply Seed257Restricted.cut {37,61} 13 0x3f89ca620b2840ca87a80a873802f29a469ec1e0a2a4a000e8829a69230a228e22a300aa00000 _ [] (by decide +kernel)
  simp

def s86 : S := (524222,[3,13,15607,75181,98047,131071,524221],84)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h86 : ¬Seed257Restricted.possible {37,61} s86 := by
  apply Seed257Restricted.cut {37,61} 14 0xa27fa03baa800003a4e3e200a27838838a230a80e88ab8002aac00000e63a0e0e1e3302c3a280a03870 _ [s85] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h85

end Seven257Post31Both
