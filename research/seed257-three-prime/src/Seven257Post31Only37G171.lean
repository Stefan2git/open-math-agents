import Seven257Restricted
import Seven257Post31Only37G166
import Seven257Post31Only37G169
import Seven257Post31Only37G170
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s513 : S := (6122,[13,37,991,6007,6121],40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h513 : ¬Seed257Restricted.possible {37,61} s513 := by
  apply Seed257Restricted.cut {37,61} 20 0x29a689a690b8c238822828689b880a6738288338382880c33888980e0e00 _ [] (by decide +kernel)
  simp

def s514 : S := (3062,[13,37,751,991,3061],36)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h514 : ¬Seed257Restricted.possible {37,61} s514 := by
  apply Seed257Restricted.cut {37,61} 15 0x2ae200e982988a20c3e0e30e20e02cd83388888880f38a06a20e0a628a123ca0a0e0a000288888830e22200 _ [s509,s512,s511,s513] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h509,h512,h511,h513⟩

def s515 : S := (752,[13,31,37,383,751],28)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h515 : ¬Seed257Restricted.possible {37,61} s515 := by
  apply Seed257Restricted.cut {37,61} 17 0x39f9cc80e2228288029c3ce338a00e360e62879830e2224de320ca6832208a6322320a0c3a222288202880 _ [s500,s514] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h500,h514⟩

end Seven257Post31Only37
