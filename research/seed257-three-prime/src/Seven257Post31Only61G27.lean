import Seven257Restricted
import Seven257Post31Only61G26
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s81 : S := (3405824,[61,751,8191,19423,131071,524287,3104887,3405823],118)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h81 : ¬Seed257Restricted.possible {37,61} s81 := by
  apply Seed257Restricted.cut {37,61} 17 0xe338e1e0f838a7838c0f838c288c038ce30378380a34e3200a38dccdce0ca20a2200 _ [s80] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h80

def s82 : S := (108973064,[61,751,1663,8191,19423,388111,1048573,33554167],113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h82 : ¬Seed257Restricted.possible {37,61} s82 := by
  apply Seed257Restricted.cut {37,61} 12 0x2ff02b80f838ce00e2828838e000b38c38e0a0e2800e384f28f02a0290 _ [] (by decide +kernel)
  simp

def s83 : S := (64600898,[61,751,1663,8191,19423,388111,1048573,33554167],113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h83 : ¬Seed257Restricted.possible {37,61} s83 := by
  apply Seed257Restricted.cut {37,61} 12 0xf9ca0e328128ca4a69f9803e0a6280e283800f322838288388288ca0e30e3040 _ [s82] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h82

end Seven257Post31Only61
