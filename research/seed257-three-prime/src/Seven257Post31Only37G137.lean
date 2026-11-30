import Seven257Restricted
import Seven257Post31Only37G136
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s411 : S := (126944,[3,103,3967,9343,12241],43)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h411 : ¬Seed257Restricted.possible {37,61} s411 := by
  apply Seed257Restricted.cut {37,61} 17 0xe82a838c28a20e330a22303888a10a60a20a2038c298e4e4c0e33272a0a0a0a2080 _ [s409] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h409

def s412 : S := (12242,[3,103,3967,9343,12241],43)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h412 : ¬Seed257Restricted.possible {37,61} s412 := by
  apply Seed257Restricted.cut {37,61} 16 0x2e0ca27383820e323ca628c03a380a129ca2932a280b888283cc02ba0288a00e82c40e68cc8e21a4000 _ [s411,s410] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h411,h410⟩

def s413 : S := (524288,[3,3967,6121,16381,131071,149503,210943,524287],107)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h413 : ¬Seed257Restricted.possible {37,61} s413 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e34eb02a068a10e281e338c38ce330a22868780f838ce0a0380f9839233a60a63029938cce1ce6280a8000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
