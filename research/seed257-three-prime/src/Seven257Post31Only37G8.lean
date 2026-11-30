import Seven257Restricted
import Seven257Post31Only37G4
import Seven257Post31Only37G6
import Seven257Post31Only37G7
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s24 : S := (3405824,[73,127,1663,7927,16381,24481,49141,131071,1048573],114)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h24 : ¬Seed257Restricted.possible {37,61} s24 := by
  apply Seed257Restricted.cut {37,61} 13 0xa6e0a1e8a2810e73ca04e73738a0c03dc39f7cc8a200a638738ca70a300e68a0a32ca00000 _ [s23,s22,s21] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h23,h22,h21⟩

def s25 : S := (1048574,[73,127,1663,7927,16381,24481,49141,131071,524287],113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h25 : ¬Seed257Restricted.possible {37,61} s25 := by
  apply Seed257Restricted.cut {37,61} 13 0xf3829a33829a22870e3c00f32803ce0a20e230a23380e00a2328ca02378a38000 _ [s14,s18,s19] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h14,h18,h19⟩

def s26 : S := (18542,[73,127,1663,6143,7927,12241,16381],73)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h26 : ¬Seed257Restricted.possible {37,61} s26 := by
  apply Seed257Restricted.cut {37,61} 15 0x38e80e372cc3ca3801e39a0688a28100a328c4e779f03e302e0b0368cc8cc0e28c0a4e28c2820 _ [s25,s24] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h25,h24⟩

end Seven257Post31Only37
