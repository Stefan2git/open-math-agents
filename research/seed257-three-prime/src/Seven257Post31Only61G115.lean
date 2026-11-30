import Seven257Restricted
import Seven257Post31Only61G99
import Seven257Post31Only61G100
import Seven257Post31Only61G101
import Seven257Post31Only61G102
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s345 : S := (752,[61,47,103,383,607],32)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h345 : ¬Seed257Restricted.possible {37,61} s345 := by
  apply Seed257Restricted.cut {37,61} 21 0x29e2828698a08a20ca20a0e8820a228180a202892888a22088830a62878388288a038c28832322880 _ [s304,s306] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h304,h306⟩

def s346 : S := (608,[19,61,47,103,383],27)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h346 : ¬Seed257Restricted.possible {37,61} s346 := by
  apply Seed257Restricted.cut {37,61} 20 0xf338e30e2280a228380a31e238c800c288a2280a0a821a4a0c38829a26248e220e038c28830cc8ce0 _ [s297,s302,s303] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h297,h302,h303⟩

def s347 : S := (131072,[19,103,487,751,3061,16381,131071],68)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h347 : ¬Seed257Restricted.possible {37,61} s347 := by
  apply Seed257Restricted.cut {37,61} 13 0x3f8ca0a31a4a1ce200ba60a2029398328cde60a260cf8393a4a0ca03883880388a2822888a228280b000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
