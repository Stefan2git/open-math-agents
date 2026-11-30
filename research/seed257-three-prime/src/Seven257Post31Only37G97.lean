import Seven257Restricted
import Seven257Post31Only37G96
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s291 : S := (507902,[8191,49141,131071,149503,210943,253951,391711],113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h291 : ¬Seed257Restricted.possible {37,61} s291 := by
  apply Seed257Restricted.cut {37,61} 15 0xf9c38cca1ccca0f938cc38ce0c00a7e4e60ca22139e369ca0a00a234a20a4e603cc0a628230 _ [s290] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h290

def s292 : S := (391712,[12241,49141,131071,149503,210943,253951,262111],113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h292 : ¬Seed257Restricted.possible {37,61} s292 := by
  apply Seed257Restricted.cut {37,61} 15 0x3988de70e3e4298328886889c38e30a7e0e3380e0e4a43880e3f38029ce0e0e038c838cc8688e0cda40a40 _ [] (by decide +kernel)
  simp

def s293 : S := (253952,[8191,12241,49141,131071,149503,210943,253951],108)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h293 : ¬Seed257Restricted.possible {37,61} s293 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e4e60ca22138a20cdf8298da438ce0c03e7234e37939c0e37329838c0e3280a20e32828200 _ [s291,s292] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h291,h292⟩

end Seven257Post31Only37
