import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s78 : S := (47492,[311,8191,18541,47491],47)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h78 : ¬Seed257Restricted.possible {37,61} s78 := by
  apply Seed257Restricted.cut {37,61} 13 0x38d8e20a29a60a03298d8e20e892ce20e038ca0ce200f82838380a200a2223388280 _ [] (by decide +kernel)
  simp

def s79 : S := (74168,[31,311,383,16381,74167],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h79 : ¬Seed257Restricted.possible {37,61} s79 := by
  apply Seed257Restricted.cut {37,61} 18 0x2d8a79a238c982889a32270c38d2980388a13928893e200 _ [] (by decide +kernel)
  simp

def s80 : S := (16382,[31,73,127,311,383,16381],45)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h80 : ¬Seed257Restricted.possible {37,61} s80 := by
  apply Seed257Restricted.cut {37,61} 17 0xa7288a082a0cca8230f1e2e3820b00a1a24e8230f8e380b1a4e387d2372820e24388c8e03a2220a80a28000 _ [s79] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h79

end Seven257Post31Only37
