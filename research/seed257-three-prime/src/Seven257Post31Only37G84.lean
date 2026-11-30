import Seven257Restricted
import Seven257Post31Only37G81
import Seven257Post31Only37G82
import Seven257Post31Only37G83
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s252 : S := (388112,[3,73,127,191,1663,16381,63487],59)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h252 : ¬Seed257Restricted.possible {37,61} s252 := by
  apply Seed257Restricted.cut {37,61} 11 0x3ae00f4e6980a30f38a86880a6828a1a84e303a0a284f0e2b03c002a28c00 _ [] (by decide +kernel)
  simp

def s253 : S := (63488,[3,73,127,191,1663,16381,63487],59)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h253 : ¬Seed257Restricted.possible {37,61} s253 := by
  apply Seed257Restricted.cut {37,61} 13 0x2a2a2182a2800ab800b28a00a86ea340e688e1a6803a82c1029e28826000 _ [s252,s251] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h252,h251⟩

def s254 : S := (16382,[3,31,73,127,191,1663,16381],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h254 : ¬Seed257Restricted.possible {37,61} s254 := by
  apply Seed257Restricted.cut {37,61} 20 0xa26c2e0e0a4a838e320bca800a82e80002a60e0a24a34a2337ce280839e2329a22220c28883800000 _ [s246,s245,s247,s250,s253] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h246,h245,h247,h250,h253⟩

end Seven257Post31Only37
