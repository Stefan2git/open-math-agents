import Seven257Restricted
import Seven257Post31BothG55
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s168 : S := (3405824,[3,61,37591,131071,262111,524287,1568767,3405823],115)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h168 : ¬Seed257Restricted.possible {37,61} s168 := by
  apply Seed257Restricted.cut {37,61} 12 0xaa807e980a2a8a000299e24e33e80aa0028a0a12a80a80a8281c0e23a80a000 _ [s167] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h167

def s169 : S := (1568768,[3,61,1663,37591,131071,262111,524287,1568767],104)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h169 : ¬Seed257Restricted.possible {37,61} s169 := by
  apply Seed257Restricted.cut {37,61} 14 0x3f84e3e0b29039e3286890b40a783e0e0c29cca1ce06892a00e3382a0a0a30a22803c3e0a038a20288a000 _ [s166,s168] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h166,h168⟩

def s170 : S := (3405824,[3,1663,37591,131071,262111,524287,1495231],98)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h170 : ¬Seed257Restricted.possible {37,61} s170 := by
  apply Seed257Restricted.cut {37,61} 14 0x3ea00e82a4a0c0a67cce1c83388288c2a0a0a0e0a02884f28282790 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
