import Seven257Restricted
import Seven257Post31Only61G66
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s210 : S := (115932,[3,61,127,751,1663,8191,9661],57)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h210 : ¬Seed257Restricted.possible {37,61} s210 := by
  apply Seed257Restricted.cut {37,61} 17 0x29a27387a6a2460e20e330e228138a20a4a60e21e42900ee280c288a8a8a00a000 _ [s200,s199] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h200,h199⟩

def s211 : S := (1048574,[3,127,1663,8191,9661,91621,131071,1048573],95)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h211 : ¬Seed257Restricted.possible {37,61} s211 := by
  apply Seed257Restricted.cut {37,61} 15 0x2a81e338322628dea30c39a6980e69a8702a000a26380e38e20e34a84a28028e8003a6900 _ [] (by decide +kernel)
  simp

def s212 : S := (524288,[3,127,1663,8191,9661,91621,131071,524287],94)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h212 : ¬Seed257Restricted.possible {37,61} s212 := by
  apply Seed257Restricted.cut {37,61} 14 0xaa806c9e37fa000f298db790a28a0a8a00038c3fc2c392a12a840e8800f37a4da24039e380a62883ca000 _ [s211] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h211

end Seven257Post31Only61
