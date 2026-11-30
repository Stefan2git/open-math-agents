import Seven257Restricted
import Seven257Post31Only61G43
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s132 : S := (2930402,[13,127,751,1951,9661,131071,1572511],78)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h132 : ¬Seed257Restricted.possible {37,61} s132 := by
  apply Seed257Restricted.cut {37,61} 13 0xe36c97f7139a2a600e24e0a22863298d29802898a0a1a27388388a0a0288a06890a80a28800 _ [s131] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h131

def s133 : S := (24572,[13,127,751,1951,9661,24571],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h133 : ¬Seed257Restricted.possible {37,61} s133 := by
  apply Seed257Restricted.cut {37,61} 14 0x38a24a2287236ca0e8298a228100b3388388ce69282328882888ca220003a80e0e221e82c32886980a00a234 _ [s130,s132] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h130,h132⟩

def s134 : S := (2147483648,[127,1951,24571,154591,1048447,1048573,6152191,109051903,2147483647],166)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h134 : ¬Seed257Restricted.possible {37,61} s134 := by
  apply Seed257Restricted.cut {37,61} 16 0x298df2838c7f80e328d290a6628288797380e3690f8280ce00 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
