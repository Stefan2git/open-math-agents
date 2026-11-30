import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s354 : S := (752,[19,47,103,383,487],30)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h354 : ¬Seed257Restricted.possible {37,61} s354 := by
  apply Seed257Restricted.cut {37,61} 20 0x3a22228828387a62982829e28220b280f300a698293980e338288388281a270a038c80a2260cc _ [] (by decide +kernel)
  simp

def s355 : S := (210944,[47,103,487,8191,19423,48991,131071],77)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h355 : ¬Seed257Restricted.possible {37,61} s355 := by
  apply Seed257Restricted.cut {37,61} 12 0x3e838638e8380cf8038a4e0e680a4a4e2260b6698c82888300e22238de4a60e3330e6333880a20e22200 _ [] (by decide +kernel)
  simp

def s356 : S := (131072,[47,103,487,8191,19423,48991,131071],77)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h356 : ¬Seed257Restricted.possible {37,61} s356 := by
  apply Seed257Restricted.cut {37,61} 13 0xe232828c37e0e6333803a31f0f13e4b28682292929e0298380399a23c3873380a2200 _ [s355] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h355

end Seven257Post31Only61
