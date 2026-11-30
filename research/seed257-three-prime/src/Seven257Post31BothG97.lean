import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s291 : S := (1685504,[3,37,61,131071,262111,786271,1685503],84)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h291 : ¬Seed257Restricted.possible {37,61} s291 := by
  apply Seed257Restricted.cut {37,61} 15 0x289a78d80fe3803e283869c2380a628838c688a1a22868ca0e3282a2b0a800ab2000000 _ [] (by decide +kernel)
  simp

def s292 : S := (786272,[3,37,61,823,24571,131071,262111],68)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h292 : ¬Seed257Restricted.possible {37,61} s292 := by
  apply Seed257Restricted.cut {37,61} 15 0x38e90e3878288884a62ca028ca3079f9da43b00ac0a30e38282b20a0281a68ca1a0a1ca0a003cd2a886d00 _ [] (by decide +kernel)
  simp

def s293 : S := (262112,[3,37,61,823,24571,131071,262111],68)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h293 : ¬Seed257Restricted.possible {37,61} s293 := by
  apply Seed257Restricted.cut {37,61} 14 0x38e0e0e1a63a0a84a0a31a20a72a0e0a23280e02a20040 _ [s292,s291] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h292,h291⟩

end Seven257Post31Both
