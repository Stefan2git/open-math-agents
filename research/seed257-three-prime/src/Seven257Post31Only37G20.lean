import Seven257Restricted
import Seven257Post31Only37G16
import Seven257Post31Only37G18
import Seven257Post31Only37G19
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s60 : S := (9344,[73,2971,3301,6121,8191],51)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h60 : ¬Seed257Restricted.possible {37,61} s60 := by
  apply Seed257Restricted.cut {37,61} 17 0x3b3698ca02a0a62840a2884a48bc2e386c220e220e00e340383888388880 _ [s50,s56,s57,s58] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h50,h56,h57,h58⟩

def s61 : S := (8192,[73,2971,3301,6121],38)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h61 : ¬Seed257Restricted.possible {37,61} s61 := by
  apply Seed257Restricted.cut {37,61} 16 0x29e738a220e2802980b8228688d8a0223688898a0238cc80e0a222882820 _ [] (by decide +kernel)
  simp

def s62 : S := (1048574,[743,1663,12241,16381,18541,131071,1048573],95)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h62 : ¬Seed257Restricted.possible {37,61} s62 := by
  apply Seed257Restricted.cut {37,61} 15 0x398a1a4b82c8a138d3980e4f8a188e30a231e22284ca93838c7f880e228432880ca0298c0 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
