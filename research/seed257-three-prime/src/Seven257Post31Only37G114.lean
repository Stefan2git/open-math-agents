import Seven257Restricted
import Seven257Post31Only37G112
import Seven257Post31Only37G113
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s342 : S := (97928,[73,103,6143,12241,16381,63487],65)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h342 : ¬Seed257Restricted.possible {37,61} s342 := by
  apply Seed257Restricted.cut {37,61} 16 0xe6287e0e378380e78d838c288388c0e22838c1a24a1e240f9e0a429e293a1380cca0e0cc28888a22300 _ [s341] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h341

def s343 : S := (16382,[31,73,103,6143,12241,16381],54)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h343 : ¬Seed257Restricted.possible {37,61} s343 := by
  apply Seed257Restricted.cut {37,61} 13 0xa3387e038c34e32822880a28230a223328c0e222888e00e228300 _ [s336,s339,s342] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h336,h339,h342⟩

def s344 : S := (253952,[73,6143,8191,12241,13183,253951],73)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h344 : ¬Seed257Restricted.possible {37,61} s344 := by
  apply Seed257Restricted.cut {37,61} 13 0x38a6382980e9e0298a20e628038a0982982ce31a4e0e0c0a698ce4c38c328883888c0a632828388228888380 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
