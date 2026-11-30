import Seven257Restricted
import Seven257Post31BothG17
import Seven257Post31BothG18
import Seven257Post31BothG19
import Seven257Post31BothG20
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s63 : S := (1952,[3,127,443,1663,1951],35)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h63 : ¬Seed257Restricted.possible {37,61} s63 := by
  apply Seed257Restricted.cut {37,61} 14 0x28a60e08a4ff40a7e0a29839c2e0e69a00a2829a28c0a28a028a3012cb0002ae000 _ [] (by decide +kernel)
  simp

def s64 : S := (1664,[3,13,61,127,443],23)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h64 : ¬Seed257Restricted.possible {37,61} s64 := by
  apply Seed257Restricted.cut {37,61} 21 0xa22269e6203e32888a0280a8812a828288288c28880b1a428300a3038c8a200a22226838a2800 _ [s53,s51,s52,s55,s58] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h53,h51,h52,h55,h58⟩

def s65 : S := (1524,[3,13,61,127,443],23)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h65 : ¬Seed257Restricted.possible {37,61} s65 := by
  apply Seed257Restricted.cut {37,61} 23 0x28ba0f838038cf338033e03e0a02e08ce22980e80a82804e688a2108e20c9a60800 _ [s64,s60,s62,s63] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h64,h60,h62,h63⟩

end Seven257Post31Both
