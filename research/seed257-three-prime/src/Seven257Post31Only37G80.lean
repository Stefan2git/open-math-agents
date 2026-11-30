import Seven257Restricted
import Seven257Post31Only37G68
import Seven257Post31Only37G79
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s240 : S := (3405824,[3,127,191,1663,16381,131071,149503,507901],90)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h240 : ¬Seed257Restricted.possible {37,61} s240 := by
  apply Seed257Restricted.cut {37,61} 14 0xfa03e0a689829ca90a0ea6820ac00ec288a280000a23369a70ab000 _ [s239] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h239

def s241 : S := (507902,[3,127,191,1663,16381,131071,149503,253951],89)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h241 : ¬Seed257Restricted.possible {37,61} s241 := by
  apply Seed257Restricted.cut {37,61} 13 0x29b37a683c3a00a328696882e290ea00e2c000f328ce8280b2c002a0a31e20e2210 _ [s206,s238] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h206,h238⟩

def s242 : S := (253952,[3,31,127,191,1663,16381,131071,149503],76)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h242 : ¬Seed257Restricted.possible {37,61} s242 := by
  apply Seed257Restricted.cut {37,61} 14 0xf829c838e0a0a1398ca68398a60e01e38c6d6c28829ca310e22808e2888a2238a0ca8ac02c002aa0000 _ [s205] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h205

end Seven257Post31Only37
