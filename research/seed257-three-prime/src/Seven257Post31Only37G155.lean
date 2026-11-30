import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s465 : S := (30260064,[3,73,383,823,131071,1048447,1048573,16248823],103)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h465 : ¬Seed257Restricted.possible {37,61} s465 := by
  apply Seed257Restricted.cut {37,61} 17 0x3e4f9280e6293b82aa000398a34efa800e6aaa00000a6228c29be28a000029c8e1b23842d0f38a00 _ [] (by decide +kernel)
  simp

def s466 : S := (25100288,[3,73,823,131071,1048447,1048573,16248823,25100287],119)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h466 : ¬Seed257Restricted.possible {37,61} s466 := by
  apply Seed257Restricted.cut {37,61} 12 0x3a80e8281f28e038e0a07a1e2237e0790e284a78ce1289e88a21000 _ [] (by decide +kernel)
  simp

def s467 : S := (2031104,[3,73,383,823,131071,1048447,1048573,2031103],100)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h467 : ¬Seed257Restricted.possible {37,61} s467 := by
  apply Seed257Restricted.cut {37,61} 14 0x2e83930e0ce1ce2332983f880a7288388a00a22828842039f3878cb2828a003ec00ce0e32880e23800 _ [s465,s466] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h465,h466⟩

end Seven257Post31Only37
