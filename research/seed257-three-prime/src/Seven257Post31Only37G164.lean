import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s492 : S := (149504,[73,103,383,8191,23773],45)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h492 : ¬Seed257Restricted.possible {37,61} s492 := by
  apply Seed257Restricted.cut {37,61} 12 0x39e24cb6328830e83a0a20c293a0a20d8e833330388838e0e263a0e0a2028880a233828838388240 _ [] (by decide +kernel)
  simp

def s493 : S := (131072,[103,743,8191,9343,98047,131071],72)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h493 : ¬Seed257Restricted.possible {37,61} s493 := by
  apply Seed257Restricted.cut {37,61} 17 0x38ce0a0a68390a6280f8e139cc33298ca1a603a0a0390ca22227338fe0383338870ce70e09298a20c0 _ [] (by decide +kernel)
  simp

def s494 : S := (744,[73,103,383,743],27)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h494 : ¬Seed257Restricted.possible {37,61} s494 := by
  apply Seed257Restricted.cut {37,61} 17 0x3a60e24e20a22029ccf828328708a220ca20e23230a306a08a0a80288a0e1289a600e268288638298881 _ [s492,s493] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h492,h493⟩

end Seven257Post31Only37
