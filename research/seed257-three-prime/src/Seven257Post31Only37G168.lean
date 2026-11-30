import Seven257Restricted
import Seven257Post31Only37G167
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s504 : S := (262112,[751,991,8191,12241,61561,131071],75)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h504 : ¬Seed257Restricted.possible {37,61} s504 := by
  apply Seed257Restricted.cut {37,61} 13 0xf8ca0a1a60e4289fe0a210a68980e298a0200b8c3a0e8290e637380298ce62838028a20b02883e0a0a080 _ [s502] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h502

def s505 : S := (262112,[751,991,8191,12241,123121],59)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h505 : ¬Seed257Restricted.possible {37,61} s505 := by
  apply Seed257Restricted.cut {37,61} 13 0x39a68d0e69a439a628700e828838e0e20e38028e206a438a662802a080a288220a288282820 _ [] (by decide +kernel)
  simp

def s506 : S := (123122,[751,991,8191,12241,61561],58)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h506 : ¬Seed257Restricted.possible {37,61} s506 := by
  apply Seed257Restricted.cut {37,61} 14 0x38a2226370b3a0a4e0788a2263738100e892e0288338883888c38c3880 _ [s504,s503] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h504,h503⟩

end Seven257Post31Only37
