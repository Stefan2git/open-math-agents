import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s372 : S := (63488,[73,4943,8191,12241,63487],57)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h372 : ¬Seed257Restricted.possible {37,61} s372 := by
  apply Seed257Restricted.cut {37,61} 15 0x29a23282824e3c883889380f838e0e2603e38380ce3203e0a20e20a20e0e20cc388888388880e22282880 _ [] (by decide +kernel)
  simp

def s373 : S := (131072,[31,73,4943,8191,24481,131071],64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h373 : ¬Seed257Restricted.possible {37,61} s373 := by
  apply Seed257Restricted.cut {37,61} 14 0x39e60ce63688a1b83828290f383338ca00a738ce3284e029a0389a000e3799c3398de780290a20 _ [] (by decide +kernel)
  simp

def s374 : S := (24482,[31,73,4943,8191,24481],47)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h374 : ¬Seed257Restricted.possible {37,61} s374 := by
  apply Seed257Restricted.cut {37,61} 17 0xa6a0b83828243ea80ea302a30b01a882a20a438ddc30a480e633230e200 _ [s373] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h373

end Seven257Post31Only37
