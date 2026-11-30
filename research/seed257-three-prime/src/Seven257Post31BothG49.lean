import Seven257Restricted
import Seven257Post31BothG46
import Seven257Post31BothG48
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s147 : S := (1952,[3,13,37,127,383,1951],33)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h147 : ¬Seed257Restricted.possible {37,61} s147 := by
  apply Seed257Restricted.cut {37,61} 17 0x29a24ae24ca0ca831839f360c3de0a08e03804e29a288c3280288d0e34a200 _ [s140,s139,s146,s145] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h140,h139,h146,h145⟩

def s148 : S := (18794,[3,61,383,1663,18793],37)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h148 : ¬Seed257Restricted.possible {37,61} s148 := by
  apply Seed257Restricted.cut {37,61} 13 0x38a4a2638398b280b8a0e200a22a04f8a18e38c4b8a0a0a3003a269ce1a8000a8200 _ [] (by decide +kernel)
  simp

def s149 : S := (195072,[3,127,1663,8191,72223,98047,131071],78)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h149 : ¬Seed257Restricted.possible {37,61} s149 := by
  apply Seed257Restricted.cut {37,61} 14 0x38e0a09f7e30f083ce0b287339cc3cb0e80e8282a0a04a2800b80e3cce02802888b8200 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
