import Seven257Restricted
import Seven257Post31Only61G98
import Seven257Post31Only61G122
import Seven257Post31Only61G123
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s372 : S := (824,[61,103,227,751],26)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h372 : ¬Seed257Restricted.possible {37,61} s372 := by
  apply Seed257Restricted.cut {37,61} 18 0xa238c33ce7280e32898a030c0e2232302888a0ca204e3690e292828828a0a021a222334 _ [s371,s369,s370] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h371,h369,h370⟩

def s373 : S := (228,[3,19,61,47,103],20)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h373 : ¬Seed257Restricted.possible {37,61} s373 := by
  apply Seed257Restricted.cut {37,61} 17 0x389e0298898a2c4a680a28e82a004a860a62028e82828800a2228238888ca0b23280b88000 _ [s295,s296,s367,s368] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h295,h296,h367,h368⟩

def s374 : S := (13184,[61,47,191,607,8191,13183],51)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h374 : ¬Seed257Restricted.possible {37,61} s374 := by
  apply Seed257Restricted.cut {37,61} 19 0x2898e0a6638c3e04a22884a4e3323829cce24a730e22269a60cc8e038c380e138a08a20c288c8879280 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
