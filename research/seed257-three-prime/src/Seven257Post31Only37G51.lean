import Seven257Restricted
import Seven257Post31Only37G46
import Seven257Post31Only37G47
import Seven257Post31Only37G50
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s153 : S := (6144,[73,191,3301,3967,6143],46)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h153 : ¬Seed257Restricted.possible {37,61} s153 := by
  apply Seed257Restricted.cut {37,61} 13 0x3f938e0a1a2438a60689293a0c8a62883688900e663282798282ca078d0e82828868921 _ [] (by decide +kernel)
  simp

def s154 : S := (4584,[3,73,191,3301,3967],35)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h154 : ¬Seed257Restricted.possible {37,61} s154 := by
  apply Seed257Restricted.cut {37,61} 17 0x3b9aa5a68a7c02a12c928000f89eb0284a1398a0a279c33282886892983880a8100 _ [s152,s153] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h152,h153⟩

def s155 : S := (3302,[3,31,73,191,3301],28)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h155 : ¬Seed257Restricted.possible {37,61} s155 := by
  apply Seed257Restricted.cut {37,61} 16 0xe628882988c88a0388a0a204e8229e08a88388838c28838800a3384f38388388a0288a033880e00 _ [s141,s140,s154] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h141,h140,h154⟩

end Seven257Post31Only37
