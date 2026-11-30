import Seven257Restricted
import Seven257Post31Only37G52
import Seven257Post31Only37G53
import Seven257Post31Only37G54
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s165 : S := (1048574,[3,191,1663,18541,63487,131071,1048447,1048573],103)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h165 : ¬Seed257Restricted.possible {37,61} s165 := by
  apply Seed257Restricted.cut {37,61} 15 0x3ca728a080a738e0a028a28301e28878a21000f69a78e08f98ca000e79a238883378dd8cce728003eb0000 _ [s163,s161,s162,s164] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h163,h161,h162,h164⟩

def s166 : S := (1048448,[3,191,1663,18541,63487,131071,524287,1048447],102)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h166 : ¬Seed257Restricted.possible {37,61} s166 := by
  apply Seed257Restricted.cut {37,61} 14 0xe2698ca1c38ca0c3cce0f8a82802a802a80b003e0a20a268e02a02a0a02a0a0a200e2cce0000 _ [s158,s160,s165] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h158,h160,h165⟩

def s167 : S := (786432,[3,191,1663,8191,18541,63487,131071,524287],95)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h167 : ¬Seed257Restricted.possible {37,61} s167 := by
  apply Seed257Restricted.cut {37,61} 13 0x388ccea02a02a0a02a0a0a2028ce00289888a0a630e280a280ba0a000 _ [s157,s166] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h157,h166⟩

end Seven257Post31Only37
