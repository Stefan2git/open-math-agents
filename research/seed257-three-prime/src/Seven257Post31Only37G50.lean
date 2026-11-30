import Seven257Restricted
import Seven257Post31Only37G47
import Seven257Post31Only37G49
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s150 : S := (16382,[3,73,191,3301,3967,8191],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h150 : ¬Seed257Restricted.possible {37,61} s150 := by
  apply Seed257Restricted.cut {37,61} 14 0xe9e03888c93e0e30a0e320a240e22228880e8280a32808a2638ce0e21e4a60280 _ [s142] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h142

def s151 : S := (131072,[3,191,3301,8191,9343,126943,131071],77)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h151 : ¬Seed257Restricted.possible {37,61} s151 := by
  apply Seed257Restricted.cut {37,61} 17 0x3e998cca660a43e20e331ce3630e370f98383a0dd8cca660a63280a60ea0a02a2028a02800ec10 _ [] (by decide +kernel)
  simp

def s152 : S := (7934,[3,73,191,3301,3967],35)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h152 : ¬Seed257Restricted.possible {37,61} s152 := by
  apply Seed257Restricted.cut {37,61} 13 0xfa0a0a820a240e8f80a0a8280a242a201a63982938288a093a02ca040e22888690 _ [s150,s149,s151] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h150,h149,h151⟩

end Seven257Post31Only37
