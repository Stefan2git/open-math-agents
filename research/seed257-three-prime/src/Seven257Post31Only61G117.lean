import Seven257Restricted
import Seven257Post31Only61G116
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s351 : S := (456608,[19,103,751,3061,8191,15583,131071],72)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h351 : ¬Seed257Restricted.possible {37,61} s351 := by
  apply Seed257Restricted.cut {37,61} 14 0xf9f880a0389fe21c0fa4ca439ce30a0e3038dce0e0e428998a0688a1038e0e28200 _ [s350] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h350

def s352 : S := (210944,[19,103,751,3061,8191,15583,131071],72)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h352 : ¬Seed257Restricted.possible {37,61} s352 := by
  apply Seed257Restricted.cut {37,61} 19 0xa23378c28a31a227280e28280a23803a6233f8c3938c82380b80a8280b28288139c0a62880e228288300 _ [s351] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h351

def s353 : S := (15584,[19,103,751,3061,8191,15583],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h353 : ¬Seed257Restricted.possible {37,61} s353 := by
  apply Seed257Restricted.cut {37,61} 13 0xb8e338738a226a002e0a80038a236900ac2b0e7793298c8038888e222302888cb3833883a0a0a200ba2000 _ [s352] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h352

end Seven257Post31Only61
