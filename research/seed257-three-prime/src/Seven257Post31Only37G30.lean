import Seven257Restricted
import Seven257Post31Only37G29
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s90 : S := (16248704,[127,8191,9343,126943,131071,524287,786271,1271167],122)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h90 : ¬Seed257Restricted.possible {37,61} s90 := by
  apply Seed257Restricted.cut {37,61} 13 0x2ca0a82938690e838de90fc298cce3729e00f2800288ce31e3840f0 _ [] (by decide +kernel)
  simp

def s91 : S := (786272,[127,8191,9343,9931,24571,126943,131071,524287],110)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h91 : ¬Seed257Restricted.possible {37,61} s91 := by
  apply Seed257Restricted.cut {37,61} 16 0xf288689c38a4fe038ce02929839e60a260a22038d398298c0a38800e783a203c0 _ [s89] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h89

def s92 : S := (262112,[127,8191,9343,9931,24571,126943,131071],91)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h92 : ¬Seed257Restricted.possible {37,61} s92 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e0a0b80ee02e0e303a0e8280a8282a0a00a238288e00438d8e300e628832881 _ [s91,s90] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h91,h90⟩

end Seven257Post31Only37
