import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s432 : S := (1568768,[103,383,7927,9343,49141,131071,1048447,1048573],110)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h432 : ¬Seed257Restricted.possible {37,61} s432 := by
  apply Seed257Restricted.cut {37,61} 13 0x2ca1a68a1f2ca281038ce1a40e79dcdc38c0e680a24b2370 _ [] (by decide +kernel)
  simp

def s433 : S := (210944,[103,383,7927,8191,9343,49141,131071],83)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h433 : ¬Seed257Restricted.possible {37,61} s433 := by
  apply Seed257Restricted.cut {37,61} 18 0xe6392888d289c79d8e4f83939a6038e303a793833828870e028c8d0298dca60e28029ca0e02884 _ [s432] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h432

def s434 : S := (16382,[103,383,6143,7927,8191,9343],63)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h434 : ¬Seed257Restricted.possible {37,61} s434 := by
  apply Seed257Restricted.cut {37,61} 13 0xe63298692a0a138c829e3280e78280cd389e4f283820a224e200e32288338282880c _ [s433] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h433

end Seven257Post31Only37
