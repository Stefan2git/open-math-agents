import Seven257Restricted
import Seven257Post31Only61G124
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s375 : S := (608,[61,47,103,191,607],31)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h375 : ¬Seed257Restricted.possible {37,61} s375 := by
  apply Seed257Restricted.cut {37,61} 17 0xe9a62862e2220a1382038888a22038838e1a223288603898ce21e80a0a200e381 _ [s374] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h374

def s376 : S := (192,[3,19,61,47,103],20)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h376 : ¬Seed257Restricted.possible {37,61} s376 := by
  apply Seed257Restricted.cut {37,61} 20 0x38899a6938288263283cf38c80ca0ce8938398a00b1ca263280e080a27929800 _ [s373,s372] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h373,h372⟩

def s377 : S := (13184,[3,61,47,8191,9661,13183],49)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h377 : ¬Seed257Restricted.possible {37,61} s377 := by
  apply Seed257Restricted.cut {37,61} 16 0x29e222ba038e4e32260288d0a4a680a200a63822883238c88c8aea2200a800aa8280069a840 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
