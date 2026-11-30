import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s336 : S := (391712,[6143,16381,131071,149503,210943,253951,391711],111)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h336 : ¬Seed257Restricted.possible {37,61} s336 := by
  apply Seed257Restricted.cut {37,61} 18 0x399a63730a73a677029a4a60e7381e633838c3038a27379e0a21ce1e0e300a228284e33830e221e438c280 _ [] (by decide +kernel)
  simp

def s337 : S := (210944,[31,73,103,6143,16381,97927,131071],74)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h337 : ¬Seed257Restricted.possible {37,61} s337 := by
  apply Seed257Restricted.cut {37,61} 18 0x38cb38380e98388288ca038a04a4e398e3688a1c3cc0388a0a21288a1e4c2888692820ca233238280 _ [] (by decide +kernel)
  simp

def s338 : S := (149504,[31,73,103,6143,16381,97927,131071],74)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h338 : ¬Seed257Restricted.possible {37,61} s338 := by
  apply Seed257Restricted.cut {37,61} 15 0xe798ce0e33838c0a22838ca200e338ce038e2800a284a21e2608390 _ [s337] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h337

end Seven257Post31Only37
