import Seven257Restricted
import Seven257Post31Only61G67
import Seven257Post31Only61G68
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s207 : S := (1048448,[127,751,1663,8191,115931,131071,499711,524287],108)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h207 : ¬Seed257Restricted.possible {37,61} s207 := by
  apply Seed257Restricted.cut {37,61} 14 0xf9a0e21e35e32ca04a48288829a6038da5e2360a630a22281ca60398a0e01e268a10 _ [s203] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h203

def s208 : S := (499712,[127,751,1663,8191,115931,131071,499711],89)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h208 : ¬Seed257Restricted.possible {37,61} s208 := by
  apply Seed257Restricted.cut {37,61} 16 0x38f9a4290e37f80a24e33838c3802983829a4a0a0a00f00a2820 _ [s207,s206] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h207,h206⟩

def s209 : S := (131072,[61,127,751,1663,8191,115931,131071],76)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h209 : ¬Seed257Restricted.possible {37,61} s209 := by
  apply Seed257Restricted.cut {37,61} 17 0x2e0a623380e381fa029280b8268a17a6232880bc0a8e0a802e00a28038a20288200 _ [s201,s208] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h201,h208⟩

end Seven257Post31Only61
