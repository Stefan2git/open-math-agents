import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s99 : S := (14435328,[3,13,37,127,16381,499423,524287,1568767],86)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h99 : ¬Seed257Restricted.possible {37,61} s99 := by
  apply Seed257Restricted.cut {37,61} 14 0x38a60e828782880e2388e33828800e2a00e23a8280a2338aa0a802a800aaca802a800002ae8000 _ [] (by decide +kernel)
  simp

def s100 : S := (499424,[3,13,37,127,383,16381,499423],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h100 : ¬Seed257Restricted.possible {37,61} s100 := by
  apply Seed257Restricted.cut {37,61} 12 0xe838ce0283c8689a282870a838a20e203a200689ca38233868a13caaa00000b83e0eab0000 _ [s99] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h99

def s101 : S := (405782,[3,13,37,127,383,15607,16381],50)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h101 : ¬Seed257Restricted.possible {37,61} s101 := by
  apply Seed257Restricted.cut {37,61} 15 0xa9c29a86980a7a1a602a1ce2e2a1aa000ae80000fc00 _ [s100] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h100

end Seven257Post31Both
