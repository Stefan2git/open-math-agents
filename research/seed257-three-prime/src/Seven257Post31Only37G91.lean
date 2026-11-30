import Seven257Restricted
import Seven257Post31Only37G90
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s273 : S := (146892,[3,31,9343,12241,13183,16381],57)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h273 : ¬Seed257Restricted.possible {37,61} s273 := by
  apply Seed257Restricted.cut {37,61} 13 0xf9238f8e03922029e820a26298cce82929802c38a2380a000b828ce18328238838c8e8c2c2880e8a0800 _ [s272] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h272

def s274 : S := (32505794,[3,31,9343,12241,13183,16381,524287,4194271],98)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h274 : ¬Seed257Restricted.possible {37,61} s274 := by
  apply Seed257Restricted.cut {37,61} 14 0x2a0fcf2a4a7ca028c0f32880038cce70ee2981a84a86801a32a2040e329e300e33329b7288028a800 _ [] (by decide +kernel)
  simp

def s275 : S := (4194272,[3,31,9343,12241,13183,16381,524287,4194271],98)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h275 : ¬Seed257Restricted.possible {37,61} s275 := by
  apply Seed257Restricted.cut {37,61} 13 0xa672a0f8e20e38139e80f1e3e2c00a6286a8000e8a1ca1ca79c298b33839380000 _ [s274] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h274

end Seven257Post31Only37
