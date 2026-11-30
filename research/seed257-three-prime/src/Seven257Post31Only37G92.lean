import Seven257Restricted
import Seven257Post31Only37G91
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s276 : S := (524288,[3,31,9343,12241,13183,16381,131071,524287],93)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h276 : ¬Seed257Restricted.possible {37,61} s276 := by
  apply Seed257Restricted.cut {37,61} 14 0xbe80a3229a0e7c3a0f00388ce0f28e0002a7929a0e300e9283a4a0ca20a28eab02a8000000 _ [s275] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h275

def s277 : S := (16382,[3,31,8191,9343,12241,13183],56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h277 : ¬Seed257Restricted.possible {37,61} s277 := by
  apply Seed257Restricted.cut {37,61} 14 0x3a3878e2881f80398a1e4e60ce22288cca2202800b8a220a00a222e28c282880a88800f284 _ [] (by decide +kernel)
  simp

def s278 : S := (11904,[3,31,103,6121,8191,9343],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h278 : ¬Seed257Restricted.possible {37,61} s278 := by
  apply Seed257Restricted.cut {37,61} 15 0xa7393a682884a20ca6292829c292ca000e89322800a3789a224e3882fa000e28a80028a200e2880 _ [s277,s273,s276] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h277,h273,h276⟩

end Seven257Post31Only37
