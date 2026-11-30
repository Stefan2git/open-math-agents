import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s249 : S := (262112,[3,823,28411,31231,262111],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h249 : ¬Seed257Restricted.possible {37,61} s249 := by
  apply Seed257Restricted.cut {37,61} 13 0x28a9c2a880ad292aa00aa4a00298ca33c0298a30a228c2a1ca0f2800f8000 _ [] (by decide +kernel)
  simp

def s250 : S := (31232,[3,823,8191,28411,31231],50)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h250 : ¬Seed257Restricted.possible {37,61} s250 := by
  apply Seed257Restricted.cut {37,61} 13 0xf7aa00a2a81a5c028a0b280a0a33288228888a3282838823888e232c0a0000 _ [s249] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h249

def s251 : S := (19752,[3,61,823,7103,8191],39)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h251 : ¬Seed257Restricted.possible {37,61} s251 := by
  apply Seed257Restricted.cut {37,61} 14 0xf9e03e0ce0a73820388cce208e20288869a222828a223802b00a881a240a32388388838886c8a1380 _ [s250] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h250

end Seven257Post31Both
