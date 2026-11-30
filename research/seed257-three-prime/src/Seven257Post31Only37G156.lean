import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s468 : S := (984333752,[3,383,131071,1048447,1048573,519962623,984333751],122)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h468 : ¬Seed257Restricted.possible {37,61} s468 := by
  apply Seed257Restricted.cut {37,61} 12 0x29a4be38e80029a72a1a2a0002ba02b00a8a002a92c2e9a40ba000a8a82800aa02a000 _ [] (by decide +kernel)
  simp

def s469 : S := (612366632,[3,383,131071,1048447,1685503,519962623,612366631],122)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h469 : ¬Seed257Restricted.possible {37,61} s469 := by
  apply Seed257Restricted.cut {37,61} 16 0x3ca0a63e32a02a0a00a6287e388a8282ca00000b828a3a828a69b800aa8002a0a840ba8002a82a0000 _ [] (by decide +kernel)
  simp

def s470 : S := (402603648,[3,73,383,3967,131071,1048447,1048573,1685503],102)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h470 : ¬Seed257Restricted.possible {37,61} s470 := by
  apply Seed257Restricted.cut {37,61} 14 0x29a0a69c30b6284a68dc38dcc7cce0e3ac2802a802ac80a80002b0a1f80a8a1a280f6a80000 _ [s468,s469] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h468,h469⟩

end Seven257Post31Only37
