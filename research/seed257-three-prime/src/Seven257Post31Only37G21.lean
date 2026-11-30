import Seven257Restricted
import Seven257Post31Only37G20
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s63 : S := (97928,[743,1663,12241,16381,18541],58)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h63 : ¬Seed257Restricted.possible {37,61} s63 := by
  apply Seed257Restricted.cut {37,61} 19 0xa82282882879e2227287380ce0e20e0e2030a889cc3a20e1ca24a20e330e332828038e780a230e243838870 _ [s62] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h62

def s64 : S := (12242,[73,127,1663,8191,11887,12241],60)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h64 : ¬Seed257Restricted.possible {37,61} s64 := by
  apply Seed257Restricted.cut {37,61} 17 0x29a60ce87a028389a738a038830e328286281ce620e20e0ce220e238882828a010 _ [] (by decide +kernel)
  simp

def s65 : S := (11888,[73,127,1663,6121,8191,11887],59)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h65 : ¬Seed257Restricted.possible {37,61} s65 := by
  apply Seed257Restricted.cut {37,61} 15 0xf28839289cca0a1c28c689dca0a20a1398c89289a2288278888280a4298e00 _ [s64] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h64

end Seven257Post31Only37
