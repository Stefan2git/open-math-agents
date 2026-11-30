import Seven257Restricted
import Seven257Post31BothG25
import Seven257Post31BothG49
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s210 : S := (6144,[37,61,127,383,1663,6143],46)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h210 : ¬Seed257Restricted.possible {37,61} s210 := by
  apply Seed257Restricted.cut {37,61} 12 0x38a288c828c8a6227c2a804a2238a0b280a2804f29a66280e32288228c000 _ [] (by decide +kernel)
  simp

def s211 : S := (1664,[3,13,37,61,127,383],28)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h211 : ¬Seed257Restricted.possible {37,61} s211 := by
  apply Seed257Restricted.cut {37,61} 21 0xe628289e4be20a238c222330ce62320e08a22689a260880000 _ [s76,s75,s147] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h76,h75,h147⟩

def s212 : S := (31232,[13,37,127,18371,31231],41)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h212 : ¬Seed257Restricted.possible {37,61} s212 := by
  apply Seed257Restricted.cut {37,61} 16 0x28a0b2ca322ca1a4e280e79a0398a2828002a2288003f1a429828980e380 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
