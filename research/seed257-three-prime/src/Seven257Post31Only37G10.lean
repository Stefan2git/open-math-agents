import Seven257Restricted
import Seven257Post31Only37G9
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s30 : S := (49142,[127,1663,7927,8191,9343,12241,49141],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h30 : ¬Seed257Restricted.possible {37,61} s30 := by
  apply Seed257Restricted.cut {37,61} 15 0x29e2872878e70e80293a80e880ba02a010a278a0a1e3f403938e77838c380f8ddf1ca0c298a780f8c0000 _ [s29,s28] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h29,h28⟩

def s31 : S := (391712,[127,1663,6143,7927,9343,16381,391711],85)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h31 : ¬Seed257Restricted.possible {37,61} s31 := by
  apply Seed257Restricted.cut {37,61} 11 0x29ce289c3e0a240a739ca63029ce0e728380a3ca000a37cf1e0389a7c0a8a000f882a0790 _ [] (by decide +kernel)
  simp

def s32 : S := (16382,[127,1663,6143,7927,8191,9343,12241],79)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h32 : ¬Seed257Restricted.possible {37,61} s32 := by
  apply Seed257Restricted.cut {37,61} 16 0xe7e0ce688de0a782800f88c6d0e388789a029e32803a30a80380b3338824a20a223322030 _ [s30] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h30

end Seven257Post31Only37
