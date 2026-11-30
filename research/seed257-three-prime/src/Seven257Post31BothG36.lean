import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s108 : S := (524288,[3,127,383,1951,61561,131071,524221,524287],95)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h108 : ¬Seed257Restricted.possible {37,61} s108 := by
  apply Seed257Restricted.cut {37,61} 12 0x3b68a63aa00aa80010eaa22880a800288d9a8240f83e280e34a828883888388380a7837388298b3000 _ [] (by decide +kernel)
  simp

def s109 : S := (524222,[3,127,383,1951,131071,262111,492487],78)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h109 : ¬Seed257Restricted.possible {37,61} s109 := by
  apply Seed257Restricted.cut {37,61} 12 0x29a84bf02a80388aa02a02a0a003a04a638c83f3283730f8288828ca209383e6280b8000e789de2872800 _ [] (by decide +kernel)
  simp

def s110 : S := (492488,[3,127,383,1951,61561,131071,262111],75)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h110 : ¬Seed257Restricted.possible {37,61} s110 := by
  apply Seed257Restricted.cut {37,61} 15 0xe799f62c00e7838da5dce0a0ce1e270e83738c78a1c38e0a280a80a28002a800 _ [s108] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h108

end Seven257Post31Both
