import Seven257Restricted
import Seven257Post31Only37G90
import Seven257Post31Only37G124
import Seven257Post31Only37G125
import Seven257Post31Only37G126
import Seven257Post31Only37G134
import Seven257Post31Only37G135
import Seven257Post31Only37G142
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s429 : S := (3968,[3,73,103,3061,3967],34)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h429 : ¬Seed257Restricted.possible {37,61} s429 := by
  apply Seed257Restricted.cut {37,61} 16 0x3a320a66980a0e2782882888689c8c8ca0a20e31a600a36782a60a20378ca09ca80a21a243000 _ [s405,s404,s403,s428] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h405,h404,h403,h428⟩

def s430 : S := (3062,[3,31,73,103,3061],27)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h430 : ¬Seed257Restricted.possible {37,61} s430 := by
  apply Seed257Restricted.cut {37,61} 22 0xe36323883888283288838388888c288a0128a180e3333872229e4e0a0288a122880a2200 _ [s378,s372,s374,s377,s429] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h378,h372,h374,h377,h429⟩

def s431 : S := (1488,[3,31,73,103,383],24)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h431 : ¬Seed257Restricted.possible {37,61} s431 := by
  apply Seed257Restricted.cut {37,61} 15 0x388e1ca08a20a22823280a20e32830e8a02e0282a0b0802a228800e2222880 _ [s271,s430] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h271,h430⟩

end Seven257Post31Only37
