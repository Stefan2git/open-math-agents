import Seven257Restricted
import Seven257Post31Only37G168
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s507 : S := (61562,[751,991,8191,12241,61561],58)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h507 : ¬Seed257Restricted.possible {37,61} s507 := by
  apply Seed257Restricted.cut {37,61} 13 0x2e0a79983a2082f80e880e080e3e2233980a33988a0a202c0288a0a1a4aa4e03e4cee4a600a4000 _ [s506,s505] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h506,h505⟩

def s508 : S := (262112,[751,991,24481,123127,131071,262111],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h508 : ¬Seed257Restricted.possible {37,61} s508 := by
  apply Seed257Restricted.cut {37,61} 15 0x298de6338281e98d3e0f8393838c4e628791a4293e34a4e1a798380e4a6038d8e1a2232872828838030 _ [] (by decide +kernel)
  simp

def s509 : S := (12242,[13,37,751,991,8191,12241],51)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h509 : ¬Seed257Restricted.possible {37,61} s509 := by
  apply Seed257Restricted.cut {37,61} 22 0x3fc3cce27e20a782882880a2230cc0a840a82224ca2221a7e33828838860e43e023883288283880a40e730 _ [s507,s508] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h507,h508⟩

end Seven257Post31Only37
