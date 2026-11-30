import Seven257Restricted
import Seven257Post31Only61G64
import Seven257Post31Only61G65
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s198 : S := (499712,[3,61,1663,9661,131071,190753,262111],80)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h198 : ¬Seed257Restricted.possible {37,61} s198 := by
  apply Seed257Restricted.cut {37,61} 14 0xf83a80e8aa800139ce34e98298a1c338e30a2828c0a303a4f000a27280a738788e138dc288df0e80280 _ [s197] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h197

def s199 : S := (196584,[3,61,1663,8191,9661,131071,190753],75)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h199 : ¬Seed257Restricted.possible {37,61} s199 := by
  apply Seed257Restricted.cut {37,61} 12 0xf8e0cc38de38288d38082c8a0a21f83838887d3cce0e238803c00a22238cca2820a0a22288200 _ [s198] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h198

def s200 : S := (190754,[3,61,127,751,1663,8191,9661,131071],74)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h200 : ¬Seed257Restricted.possible {37,61} s200 := by
  apply Seed257Restricted.cut {37,61} 20 0x3de689e6387338ca0e10e373336888d3c0e338000a4e2628202888a2200 _ [s196,s194,s193,s195] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h196,h194,h193,h195⟩

end Seven257Post31Only61
