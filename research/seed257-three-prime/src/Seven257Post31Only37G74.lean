import Seven257Restricted
import Seven257Post31Only37G71
import Seven257Post31Only37G72
import Seven257Post31Only37G73
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s222 : S := (2147483648,[3,127,191,1663,149503,524287,8126431,33548287,33554167,2147483647],163)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h222 : ¬Seed257Restricted.possible {37,61} s222 := by
  apply Seed257Restricted.cut {37,61} 12 0xb3e34a428f290a738f838c0288dac438a1a7d0298e8329e7038e00f828c7ca0e0e3880000 _ [s221] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h221

def s223 : S := (33554168,[3,127,191,1663,149503,524287,8126431,33548287,33554167],132)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h223 : ¬Seed257Restricted.possible {37,61} s223 := by
  apply Seed257Restricted.cut {37,61} 13 0xe2287e60e82803a0a2a07aa040e3a3380ba0ba6b000000 _ [s222] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h222

def s224 : S := (33548288,[3,127,191,1663,16381,149503,524287,4194271,8126431],118)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h224 : ¬Seed257Restricted.possible {37,61} s224 := by
  apply Seed257Restricted.cut {37,61} 19 0x39e79e229e82939c138ca1ce38a38ac2a0000298ce1a7ea20038ab802a0aab000000000 _ [s218,s213,s216,s217] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h218,h213,h216,h217⟩

end Seven257Post31Only37
