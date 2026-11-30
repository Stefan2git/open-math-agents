import Seven257Restricted
import Seven257Post31Only37G115
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s348 : S := (1048448,[31,73,6143,8191,13183,131071,524287,783421],102)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h348 : ¬Seed257Restricted.possible {37,61} s348 := by
  apply Seed257Restricted.cut {37,61} 14 0x2e1a2830f8298a070e338288728689e0e24a288ca0a206900e7c30a34e0 _ [] (by decide +kernel)
  simp

def s349 : S := (783422,[31,73,6143,8191,13183,131071,524287,783421],102)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h349 : ¬Seed257Restricted.possible {37,61} s349 := by
  apply Seed257Restricted.cut {37,61} 14 0xe28783a0a6988288ce00388e30a2880a2c28a013ca0e0e30a40e2840 _ [s348,s346,s347] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h348,h346,h347⟩

def s350 : S := (391712,[31,73,6143,8191,13183,131071,391711],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h350 : ¬Seed257Restricted.possible {37,61} s350 := by
  apply Seed257Restricted.cut {37,61} 18 0xe689e0a630289383f8b3803338c0cce03de38c39292e2870e37280a25ca2600f4a60e20e00a62238880 _ [s349] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h349

end Seven257Post31Only37
