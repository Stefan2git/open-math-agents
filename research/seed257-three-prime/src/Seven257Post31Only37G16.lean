import Seven257Restricted
import Seven257Post31Only37G12
import Seven257Post31Only37G13
import Seven257Post31Only37G14
import Seven257Post31Only37G15
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s48 : S := (992,[13,31,73,383,761],29)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h48 : ¬Seed257Restricted.possible {37,61} s48 := by
  apply Seed257Restricted.cut {37,61} 17 0xb83e0e23028ccce20e3383828881a2886903e0a31e338790a0298029dca08382880e2220e22238882220a0 _ [s43,s47,s46] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h43,h47,h46⟩

def s49 : S := (762,[3,13,31,73,127,383],28)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h49 : ¬Seed257Restricted.possible {37,61} s49 := by
  apply Seed257Restricted.cut {37,61} 17 0x2a09e6823e224e8232000e2732232888a208a202c0a0380e2298c8a208a20ca2220a08c8a22c2c00 _ [s42,s38,s41,s40] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h42,h38,h41,h40⟩

def s50 : S := (26408,[73,6121,16381,23767,26407],58)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h50 : ¬Seed257Restricted.possible {37,61} s50 := by
  apply Seed257Restricted.cut {37,61} 17 0x38e30e98c388a0690b0a783d8e2220a2228c4e688838f0e30e388280a2328a013a40f3838c03893838cc2890 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
