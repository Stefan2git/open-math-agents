import Seven257Restricted
import Seven257Post31Only61G18
import Seven257Post31Only61G31
import Seven257Post31Only61G33
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s102 : S := (752,[13,61,127,191,607,751],39)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h102 : ¬Seed257Restricted.possible {37,61} s102 := by
  apply Seed257Restricted.cut {37,61} 18 0xe3876e39a2200a24e80e88286900a3803e30e330e231a4ce0e270e0a220a22208e20a8a0c82e2000 _ [s54,s94,s101] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h54,h94,h101⟩

def s103 : S := (101294,[19,127,191,6007,16381,50647],57)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h103 : ¬Seed257Restricted.possible {37,61} s103 := by
  apply Seed257Restricted.cut {37,61} 15 0x3e3680ef438a242c3a080f3282c8a00e3281ee0e4b83e0e030e30c28da60e40e2889838a00a6283e0281a224 _ [] (by decide +kernel)
  simp

def s104 : S := (15584,[13,19,127,191,487,6007,8191],53)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h104 : ¬Seed257Restricted.possible {37,61} s104 := by
  apply Seed257Restricted.cut {37,61} 16 0xfa038f30ec28a03cc02928689389a269aa60028a20a30a22683a0e2008ca828002a80a810b4 _ [s103] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h103

end Seven257Post31Only61
