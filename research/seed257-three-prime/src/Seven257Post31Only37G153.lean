import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s459 : S := (3145722,[3,73,823,131071,524287,1048447,1568767,2031103],111)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h459 : ¬Seed257Restricted.possible {37,61} s459 := by
  apply Seed257Restricted.cut {37,61} 16 0x38cc8f8638e3380298a780b8ca24a1a35e2680a40f328e00e8280e282c28800e378c0 _ [] (by decide +kernel)
  simp

def s460 : S := (16777184,[3,73,3967,524287,1048447,1568767,1685503,4194271],118)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h460 : ¬Seed257Restricted.possible {37,61} s460 := by
  apply Seed257Restricted.cut {37,61} 14 0x3e80b4ce3880a39aa2043a1b039f2932e2a0a00aa000e90a82a0028a0e0a228c00 _ [] (by decide +kernel)
  simp

def s461 : S := (1685504,[3,73,3967,131071,524287,1048447,1568767,1685503],113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h461 : ¬Seed257Restricted.possible {37,61} s461 := by
  apply Seed257Restricted.cut {37,61} 16 0xe33a4f8d8a03a4e003f8a31a4ab06a1280b339b4290a63300f388e303ea2000fe00388a21a5a38693800 _ [s460] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h460

end Seven257Post31Only37
