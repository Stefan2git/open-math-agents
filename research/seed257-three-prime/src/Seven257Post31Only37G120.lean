import Seven257Restricted
import Seven257Post31Only37G119
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s360 : S := (13184,[31,73,6143,8191,12241,13183],60)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h360 : ¬Seed257Restricted.possible {37,61} s360 := by
  apply Seed257Restricted.cut {37,61} 13 0x2a628298a1a0e93e000e260e298a0e382872838380d0e2833888c00 _ [s359,s358] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h359,h358⟩

def s361 : S := (12242,[31,73,103,6121,6143,8191],52)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h361 : ¬Seed257Restricted.possible {37,61} s361 := by
  apply Seed257Restricted.cut {37,61} 17 0x38ca09ca1e35fa226903a224a63380e30e2828280e13888c828888868888ca139a420e27928230 _ [] (by decide +kernel)
  simp

def s362 : S := (253952,[6121,8191,9343,24571,131071,210943,253951],102)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h362 : ¬Seed257Restricted.possible {37,61} s362 := by
  apply Seed257Restricted.cut {37,61} 13 0x3a7cc3a4ce0693338ce00e6929b60e0ccce03e0e0e334e20e70a227280e00e383828882888c383888a080 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
