import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s198 : S := (12484544,[73,16381,131071,1048573,1270531,8126431,12484543],120)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h198 : ¬Seed257Restricted.possible {37,61} s198 := by
  apply Seed257Restricted.cut {37,61} 19 0x3a21da7fe038d0a38e203ce0e3039fc298a4a600f3cc38d8e0a20ce0388a0a200a23028d339800 _ [] (by decide +kernel)
  simp

def s199 : S := (892352,[73,191,1663,16381,131071,195071,253951,524287],106)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h199 : ¬Seed257Restricted.possible {37,61} s199 := by
  apply Seed257Restricted.cut {37,61} 15 0xe3238c869a2870e3380ca780f8298c0e282828838a04388a0a21a40e2222888a04e322330 _ [s198] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h198

def s200 : S := (223088,[31,73,191,1663,16381,131071,195071],74)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h200 : ¬Seed257Restricted.possible {37,61} s200 := by
  apply Seed257Restricted.cut {37,61} 16 0xe988298e48f0e37c0a6368880fce03e4e0a230e3038ca0e20288c388288884a02890 _ [s199] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h199

end Seven257Post31Only37
