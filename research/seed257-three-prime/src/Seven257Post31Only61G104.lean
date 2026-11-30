import Seven257Restricted
import Seven257Post31Only61G103
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s312 : S := (391712,[61,103,6007,12241,19423,131071,262111],84)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h312 : ¬Seed257Restricted.possible {37,61} s312 := by
  apply Seed257Restricted.cut {37,61} 14 0x38ce0a2282881ac5f8298e07a129c799ca00e8690e79338c8383388380e4a223820e2228822880 _ [] (by decide +kernel)
  simp

def s313 : S := (262112,[61,103,6007,12241,19423,131071,262111],84)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h313 : ¬Seed257Restricted.possible {37,61} s313 := by
  apply Seed257Restricted.cut {37,61} 15 0x398ce87a6929820e0cc388c8c0e688a80a0a2139e0e20a4e20e0e08388c2800 _ [s312,s311] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h312,h311⟩

def s314 : S := (262112,[61,6007,8191,12241,19423,131071,210943],90)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h314 : ¬Seed257Restricted.possible {37,61} s314 := by
  apply Seed257Restricted.cut {37,61} 17 0x39a7880e3378ce330e338793838c4e0b7281e30e270e038880f98c298c2883388880 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
