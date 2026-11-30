import Seven257Restricted
import Seven257Post31BothG39
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s120 : S := (249728,[3,127,383,8191,123121,249727],61)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h120 : ¬Seed257Restricted.possible {37,61} s120 := by
  apply Seed257Restricted.cut {37,61} 16 0x3a4a234e3638d8f388a623d02ca62869829388e069b8029e80a8003a8680a3c002888a22288804 _ [] (by decide +kernel)
  simp

def s121 : S := (780288,[3,127,383,1951,8191,246241,524287],74)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h121 : ¬Seed257Restricted.possible {37,61} s121 := by
  apply Seed257Restricted.cut {37,61} 16 0x28e4a4a788a342e4e223ce2980e28800e98e60f8286932282a1a88003fa80002cea428a00fa800a82a000 _ [] (by decide +kernel)
  simp

def s122 : S := (246242,[3,127,383,1951,8191,123121],54)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h122 : ¬Seed257Restricted.possible {37,61} s122 := by
  apply Seed257Restricted.cut {37,61} 15 0x3e0ae0c2828e0c6889883ce1cc3e20e33868830a82a06c3a000aa00388a222888c0a810 _ [s119,s120] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h119,h120⟩

end Seven257Post31Both
