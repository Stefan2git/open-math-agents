import Seven257Restricted
import Seven257Post31Only37G52
import Seven257Post31Only37G55
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s168 : S := (262112,[3,191,1663,8191,18541,63487,131071],76)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h168 : ¬Seed257Restricted.possible {37,61} s168 := by
  apply Seed257Restricted.cut {37,61} 11 0xa73829382a18f9e0e03939e0a630a2000be0388c388a0e0e03888c38388a20b081 _ [s167] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h167

def s169 : S := (63488,[3,31,191,1663,8191,18541],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h169 : ¬Seed257Restricted.possible {37,61} s169 := by
  apply Seed257Restricted.cut {37,61} 17 0xfa220dc8390a232338320a62e80a20ce260e36280e2038ce60e30e20e20328888832288e233832880a800 _ [s156] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h156

def s170 : S := (18542,[3,31,191,1663,8191,18541],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h170 : ¬Seed257Restricted.possible {37,61} s170 := by
  apply Seed257Restricted.cut {37,61} 15 0x38cca20a2288878e08e98ca00a2388832798cce72802b000a268888ce08e20c00 _ [s169,s168] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h169,h168⟩

end Seven257Post31Only37
