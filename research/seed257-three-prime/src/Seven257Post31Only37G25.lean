import Seven257Restricted
import Seven257Post31Only37G16
import Seven257Post31Only37G19
import Seven257Post31Only37G20
import Seven257Post31Only37G24
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s75 : S := (3062,[73,127,1663,2971,3061],43)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h75 : ¬Seed257Restricted.possible {37,61} s75 := by
  apply Seed257Restricted.cut {37,61} 21 0xf939e839280a67d03cc2883cca0c8288893e338ccc0ca4e0c8e220a2220a0c3c3ca01a62869a033288c0 _ [s74] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h74

def s76 : S := (1664,[13,73,127,743,1531],33)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h76 : ¬Seed257Restricted.possible {37,61} s76 := by
  apply Seed257Restricted.cut {37,61} 18 0xa3889e89a029f80a220a22288200c00e222320a2222388a220a030a0e23283833288882822c830 _ [s61,s60,s59] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h61,h60,h59⟩

def s77 : S := (744,[3,13,31,73,127,383],28)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h77 : ¬Seed257Restricted.possible {37,61} s77 := by
  apply Seed257Restricted.cut {37,61} 18 0x3a4e80a68a1c0a26288320cca622888a0ce2122883a64e4e0a22c80e4b24ce20ce204e22288700 _ [s49,s48] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h49,h48⟩

end Seven257Post31Only37
