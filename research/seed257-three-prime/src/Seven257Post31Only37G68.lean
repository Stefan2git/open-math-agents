import Seven257Restricted
import Seven257Post31Only37G67
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s204 : S := (2474544,[3,31,1663,16381,131071,149503,524287,776221],100)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h204 : ¬Seed257Restricted.possible {37,61} s204 := by
  apply Seed257Restricted.cut {37,61} 14 0x38cdb838383c3ca680e3f02ca00a22872a21cb8a82a002ba0000e332a0ccb8a82828802a8e00078a000 _ [] (by decide +kernel)
  simp

def s205 : S := (393144,[3,31,1663,16381,131071,149503,388111],80)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h205 : ¬Seed257Restricted.possible {37,61} s205 := by
  apply Seed257Restricted.cut {37,61} 14 0x38e22734e029e60fe30298e2800e73ccc28a028a1e00a783e0e281a48cf801f8c8f228828040e7380 _ [s203,s204] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h203,h204⟩

def s206 : S := (582168,[3,127,191,1663,16381,131071,149503,253951],89)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h206 : ¬Seed257Restricted.possible {37,61} s206 := by
  apply Seed257Restricted.cut {37,61} 13 0x3f3283878930e24e278ce630ce298a30389a438ca0038a0a6328c1e28a04c3e0e34cce38428cea000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
