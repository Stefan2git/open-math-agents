import Seven257Restricted
import Seven257Post31Only61G69
import Seven257Post31Only61G70
import Seven257Post31Only61G71
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s216 : S := (48768,[3,61,127,751,1663,8191,9661],57)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h216 : ¬Seed257Restricted.possible {37,61} s216 := by
  apply Seed257Restricted.cut {37,61} 17 0x3e222883a2780a6280a200f882a1a608e203803e620e8ca038b2230a280229880e2220a22283000 _ [s210,s209,s214,s215] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h210,h209,h214,h215⟩

def s217 : S := (9662,[3,61,127,751,1663,4831,8191],56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h217 : ¬Seed257Restricted.possible {37,61} s217 := by
  apply Seed257Restricted.cut {37,61} 14 0x2a1a2633838869278ce08a20983e08e24e0e20ac2aa003a803a80a800288f28a002a0a00 _ [] (by decide +kernel)
  simp

def s218 : S := (262112,[61,127,1663,9011,154591,262111],68)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h218 : ¬Seed257Restricted.possible {37,61} s218 := by
  apply Seed257Restricted.cut {37,61} 12 0x3889e2278a288240fe220a9233c38a0038a3c0a223882438b938ca00f398a0a03c2a0c8e6830c0e382600 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
