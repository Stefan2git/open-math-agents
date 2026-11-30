import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s180 : S := (453602,[127,1663,16381,31231,49141,131071,226801],93)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h180 : ¬Seed257Restricted.possible {37,61} s180 := by
  apply Seed257Restricted.cut {37,61} 13 0x38f0f1b7e282843e0e31ce6284a282870e00fe038dd8e0a038ca078ce30e380f21ca63138889a2840c _ [] (by decide +kernel)
  simp

def s181 : S := (4194272,[151,1663,16381,31231,49141,190753,524287,4194271],117)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h181 : ¬Seed257Restricted.possible {37,61} s181 := by
  apply Seed257Restricted.cut {37,61} 13 0x29e0fa7288c03a73a4cc38ce1ce0f383800e388e38000a7838c38ce0388a02880 _ [] (by decide +kernel)
  simp

def s182 : S := (31232,[127,151,751,1663,16381,24571,31231],74)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h182 : ¬Seed257Restricted.possible {37,61} s182 := by
  apply Seed257Restricted.cut {37,61} 18 0x29a639c0e98dc38a0380f369c3283838828c38c38c2802928f1a638cda58a028a1280a36338e10390a881a4 _ [s180,s181] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h180,h181⟩

end Seven257Post31Only61
